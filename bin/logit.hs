import Base1
import Prelude  ( (^) )

import Debug.Trace  ( trace, traceShow )

-- base --------------------------------

import System.IO  ( Handle, stdin )

-- base-plus ---------------------------

import BasePlus.BytesParse  ( parseBytes, parseBytesHelp )
import BasePlus.New         ( new )

-- exceptions --------------------------

import Control.Monad.Catch  ( MonadMask )

-- fpath -------------------------------

import FPath.AbsFile           ( AbsFile )
import FPath.Basename          ( basename )
import FPath.Dirname           ( dirname )
import FPath.Error.FPathError  ( FPathIOError )
import FPath.FileLike          ( dirfile )

-- logging-effect ----------------------

import Control.Monad.Log  ( LoggingT, MonadLog, Severity( Informational ) )

-- monaderror-io -----------------------

import MonadError.IO.Error    ( ioError )
import MonadError.IO.IOError  ( IOError )
import MonadError.IO.IOErr    ( isEOFError )

-- monadio-plus ------------------------

import MonadIO            ( warn )
import MonadIO.Directory  ( mkGlobRegex )
import MonadIO.File       ( AccessMode( ACCESS_W ), access )
import MonadIO.FPath      ( pResolve )
import MonadIO.FileSize   ( HasMaxFileSize( maxFileSize ), MaxFileSize )

-- optparse-applicative ----------------

import Options.Applicative  ( Parser
                            , argument, eitherReader, flag, flag', help, helper
                            , long, metavar, option, progDesc, short, str, value
                            )

-- optparse-plus -----------------------

import OptParsePlus  ( parseOpts )

-- prettyprinter -----------------------

import Prettyprinter  ( SimpleDocStream )

-- prettyprinter-ansi-terminal ---------

import Prettyprinter.Render.Terminal  ( AnsiStyle )

-- text --------------------------------

import qualified Data.Text     as  T
import qualified Data.Text.IO  as  TIO

------------------------------------------------------------
--                     local imports                      --
------------------------------------------------------------

import LogPlus                  ( errT, logIO', logToFiles' )
import LogPlus.Compressor       ( compressorMay, compressPzstd )
import LogPlus.CompressorThread       ( HasCompressorThreadMay )
import LogPlus.FileSizeRotator  ( fileSizeRotator )
import LogPlus.FileTimeRotator  ( fileTimeRotator )
import LogPlus.Log              ( Log )
import LogPlus.MaxFiles         ( MaxFiles )
import LogPlus.Render           ( renderWithTimestamp )

--------------------------------------------------------------------------------

data Compress = CompressPzstd | NoCompress

data DoTimeStamp = DoTimeStamp | NoTimeStamp

data RotateType = SizeRotate MaxFileSize | DayRotate

data Options = Options { _fn          ∷ 𝕋
                       , _compress    ∷ Compress
                       -- XXX , _maxsz       ∷ MaxFileSize
                       , _noTimeStamp ∷ DoTimeStamp
                       , _rotateType  ∷ RotateType
                       }

----------

{- XXX
instance HasMaxFileSize Options where
  maxFileSize = lens _maxsz (\ o z → o { _maxsz = z })
-}

----------------------------------------

parseOptions ∷ Parser Options
parseOptions =
  let arg_meta = metavar "FILE" ◇ help "file to query"
      day_rotate_fields = ю [ short 'd', long "rotate-by-day", long "day-rotate"
                            , help "rotate log files every day" ]
      max_size_help     = help ("Maximum log size.  " ◇ T.unpack parseBytesHelp)
      max_size_fields   = ю [ short 's' ,long "max-size", max_size_help
                            , value (new @MaxFileSize @Word64 1_024^(2∷ℤ)) ]
      max_size_option   = option (eitherReader $ new ⊳⊳ parseBytes)
                                 max_size_fields
  in  Options ⊳ argument str arg_meta
              ⊵ flag CompressPzstd NoCompress
                     (ю [ short 'N' ,long "no-compress"
                        , help "do not compress old logs" ])
              -- ⊵ max_size_option -- XXX
              ⊵ flag DoTimeStamp NoTimeStamp
                     (ю [ short 't', long "no-timestamp", long "no-ts"
                        , help "do not prepend each line with a timestamp" ])
              ⊵ ((SizeRotate ⊳ max_size_option) ∤ (flag' DayRotate day_rotate_fields))
{-
                     flag SizeRotate DayRotate
                     (ю [ short 'd', long "rotate-by-day", long "day-rotate"
                        , help "rotate log files every day" ])
-}
------------------------------------------------------------

-- XXX move these into MonadError.IO?
{-| throw an ε into IO as a user error -}
ԙ ∷ ∀ ε α μ . (MonadIO μ, Printable ε) ⇒ ExceptT ε μ α → μ α
ԙ f = ѥ f ≫ \ case
         𝓛 e → ioError (userE $ toString e)
         𝓡 r → return r

--------------------

я ∷ ∀ α μ . (MonadIO μ) ⇒ ExceptT FPathIOError μ α → μ α
я = ԙ

-- main ----------------------------------------------------

{-| read a single line, return it; return `Nothing` at EOF, throw any other
    errors -}
doOneLine ∷ ∀ ε μ . (MonadIO μ, AsIOError ε, MonadError ε μ) => Handle → μ (𝕄 𝕋)
doOneLine h = traceShow "doOneLine" $
  ѥ (asIOError (liftIO $ TIO.hGetLine h)) ≫ \ case
    𝓛 e | isEOFError e → return 𝓝
        | otherwise → throwError e
    𝓡 l → return $ 𝓙 l

----------------------------------------

{-| read a single line, write it to log, rinse & repeat until EOF -}
doManyLines ∷ ∀ ε ω μ . (MonadIO μ, AsIOError ε, MonadError ε μ,
                         MonadLog (Log ω) μ, Default ω) => Handle → μ ()
doManyLines h = let go l = logIO' Informational l ⪼ doManyLines h
                in  doOneLine h ≫ maybe (return ()) go

----------------------------------------

main ∷ IO ()
main = do
  -- XXX add option to log time + format
  -- We can't use stdmain here, as stdmain is dependent on log-plus
  opts ← parseOpts (progDesc "write to logs") (parseOptions ⊴ helper)
  -- XXX resolve local filenames
  -- cwd ∷ AbsDir ← getCwd_
  fn ← я (pResolve @AbsFile $ _fn opts) ≫ \ fn →
         я (access ACCESS_W fn) ≫ \ case
           𝓝   → let dn = fn ⊣ dirname
                 in  я (access ACCESS_W dn) ≫ \ case
                   𝓝   → ioError (userE $ [fmt|no such dir: '%T'|] dn)
                   𝓙 𝓣 → return fn
                   𝓙 𝓕 → ioError (userE $ [fmt|dir not writable: '%T'|] dn)
           𝓙 𝓣 → return fn
           𝓙 𝓕 → ioError (userE $ [fmt|file not writable: '%T'|] fn)

  warn $ [fmtT|fn: '%T'|] fn

  let log_renderers    = case _noTimeStamp opts of
                                   NoTimeStamp → []
                                   DoTimeStamp → [renderWithTimestamp]
      log_transformers = []
      compressor = case _compress opts of CompressPzstd → 𝓙 compressPzstd
                                          NoCompress    → 𝓝
-- XXX      fsr_opts         = new (10 ∷ MaxFiles) & compressorMay ⊢ compressor
-- XXX                                             & maxFileSize ⊢ (opts ⊣ maxFileSize)
      -- XXX check that all options are covered
      ftr_opts         = new (fn ⊣ dirname,
                              mkGlobRegex (toString (basename fn) ◇ "-*"))
                           & compressorMay ⊢ compressor
{-
                                             & maxFileSize ⊢ (opts ⊣ maxFileSize)
                         where compressor = case _compress opts of
                                              CompressPzstd → 𝓙 compressPzstd
                                              NoCompress    → 𝓝 -}

      logRender ∷ ∀ α σ μ . (MonadIO μ, MonadMask μ, HasCompressorThreadMay σ, Default σ) =>
                  (𝕄 σ → SimpleDocStream AnsiStyle → 𝕋 → IO (Handle, σ))
                → LoggingT (Log ()) μ α → μ α
      logRender rt = fst ⩺ logToFiles' {- XXX 𝓝 -} (𝓙 def) 𝓝 log_renderers log_transformers rt

      roti ∷ ∀ α μ . (MonadIO μ, MonadMask μ) => LoggingT (Log ()) μ α → μ α
      roti = case _rotateType opts of
               SizeRotate max_file_size →
                 -- XXX check that all options are covered
                 let fsr_opts =
                       new (10 ∷ MaxFiles) & compressorMay ⊢ compressor
                                           & maxFileSize   ⊢ max_file_size
                 in  logRender (fileSizeRotator fsr_opts fn)
               DayRotate  →
                 logRender (fileTimeRotator ftr_opts (snd $ fn ⊣ dirfile))

  roti $ ѥ (doManyLines @IOError stdin) ≫ \ case
          𝓡 () → return ()
          𝓛 e  → errT @() $ [fmt|%T|] e

-- that's all, folks! ----------------------------
