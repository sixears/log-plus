import Base1
import Prelude  ( (^) )

-- base --------------------------------

import System.IO  ( Handle, stdin )

-- base-plus ---------------------------

import BasePlus.BytesParse  ( parseBytes, parseBytesHelp )
import BasePlus.FilePerms   ( filePermsHelpDoc, parseFilePermsE, permLSTxt )
import BasePlus.New         ( new )
import BasePlus.Word16      ( word16 )

-- base-unicode-symbols ----------------

import Prelude.Unicode  ( (×) )

-- exceptions --------------------------

import Control.Monad.Catch  ( MonadMask )

-- fpath -------------------------------

import FPath.AbsFile           ( AbsFile )
import FPath.Basename          ( basename )
import FPath.Dirname           ( dirname )
import FPath.Error.FPathError  ( FPathIOError )
import FPath.FileLike          ( dirfile )

-- lens --------------------------------

import Control.Lens.Getter  ( view )
import Control.Lens.Iso     ( from )
import Control.Lens.Wrapped ( _Wrapped' )

-- logging-effect ----------------------

import Control.Monad.Log  ( LoggingT, MonadLog, Severity( Informational ) )

-- monaderror-io -----------------------

import MonadError.IO.Error    ( ԙ, ioError )
import MonadError.IO.IOError  ( IOError )
import MonadError.IO.IOErr    ( isEOFError )

-- monadio-plus ------------------------

import MonadIO            ( warn )
import MonadIO.Directory  ( mkGlobRegex )
import MonadIO.File       ( AccessMode( ACCESS_W ), access )
import MonadIO.FileMode   ( HasFileMode( fileMode ) )
import MonadIO.FPath      ( pResolve )
import MonadIO.FileSize   ( HasFileSize( fileSizeWord64 )
                          , HasMaxFileSize( maxFileSize ), MaxFileSize )

-- optparse-applicative ----------------

import Options.Applicative  ( Parser
                            , argument, eitherReader, flag, flag', help, helpDoc
                            , helper, long, metavar, option, progDesc, short
                            , showDefaultWith, str, value
                            )

-- optparse-plus -----------------------

import OptParsePlus  ( parsecReadM, parseOpts )

-- parsec-plus -------------------------

import ParsecPlus  ( parseNonNegIntegral )

-- parsers -----------------------------

import Text.Parser.Combinators  ( choice )

-- prettyprinter -----------------------

import Prettyprinter  ( SimpleDocStream, vsep )

-- prettyprinter-ansi-terminal ---------

import Prettyprinter.Render.Terminal  ( AnsiStyle )

-- text --------------------------------

import qualified Data.Text     as  T
import qualified Data.Text.IO  as  TIO

-- time --------------------------------

import Data.Time.Clock  ( UTCTime )

-- unix --------------------------------

import System.Posix.Types  ( CMode( CMode ), FileMode )

------------------------------------------------------------
--                     local imports                      --
------------------------------------------------------------

import LogPlus                         ( errT, logIO', logToFiles' )
import LogPlus.Compressor              ( compressorMay, compressPzstd )
import LogPlus.CompressorThread        ( HasCompressorThreadMay )
import LogPlus.FileSizeRotator         ( fileSizeRotator )
import LogPlus.FileTimeRotator         ( fileTimeRotator )
import LogPlus.FileTimeRotatorOptions  ( FileTimeRotatorOptions )
import LogPlus.Log                     ( Log )
import LogPlus.MaxFiles                ( HasMaxFiles( maxFiles, maxFiles16 )
                                       , MaxFiles )
import LogPlus.Render                  ( renderWithTimestamp )
import LogPlus.TimeFilenameGenerator   ( TimeFilenameGenerator
                                       , dayFilenameGenerator
                                       , hourFilenameGenerator
                                       , minuteFilenameGenerator
                                       , secondFilenameGenerator
                                       )

--------------------------------------------------------------------------------

data Compress = CompressPzstd | NoCompress

data DoTimeStamp = DoTimeStamp | NoTimeStamp

data RotateType = DayRotate | HourRotate | MinuteRotate | SecondRotate
                | SizeRotate MaxFileSize

data Options = Options { _fn          ∷ 𝕋
                       , _compress    ∷ Compress
                       , _perms       ∷ FileMode
                       , _maxFiles    ∷ MaxFiles
                       , _noTimeStamp ∷ DoTimeStamp
                       , _rotateType  ∷ RotateType
                       }

----------

instance HasFileMode Options where
  fileMode = lens _perms (\ o p → o { _perms = p })

----------

instance HasMaxFiles Options where
  maxFiles = lens _maxFiles (\ o f → o { _maxFiles = f })

----------------------------------------

parseOptions ∷ Parser Options
parseOptions =
  let arg_meta = metavar "FILE" ◇ help "file to query"

      file_perm_fields  =
        let default_view = T.unpack ∘ permLSTxt ∘ fromIntegral ∘ view _Wrapped'
        in  ю [ short 'p', long "perms", metavar "PERMS", value (CMode 0o0644)
              , helpDoc (𝓙 $ vsep [ filePermsHelpDoc, "", "" ])
              , showDefaultWith default_view
              ]
      file_perm_option  =
        option ((CMode ∘ fromIntegral) ⊳ eitherReader parseFilePermsE)
               file_perm_fields

      max_files_option  =
        option ((view $ from word16) ⊳ parsecReadM "-f" parseNonNegIntegral) $
          ю [ short 'f', long "max-files", metavar "MAX-FILES", value 10
            , help "number of log files to keep"
            , showDefaultWith ([fmt|%d|] ∘ view maxFiles16)
            ]

      max_size_help     = help ("Maximum log size.  " ◇ T.unpack parseBytesHelp)
      max_size_fields   = ю [ short 's' ,long "max-size", max_size_help
                            , metavar "MAX-FILE-SIZE"
                            , value (new @MaxFileSize @Word64 (100×1_024^(2∷ℤ)))
                            , showDefaultWith ([fmt|%Y|] ∘ view fileSizeWord64)
                            ]
      max_size_option   = option (eitherReader $ new ⊳⊳ parseBytes)
                                 max_size_fields

      day_rotate_fields    = ю [ short 'D', long "rotate-by-day"
                               , long "day-rotate"
                               , help "rotate log files every day"
                               ]
      hour_rotate_fields   = ю [ short 'H', long "rotate-by-hour"
                               , long "hour-rotate"
                               , help "rotate log files every hour"
                               ]
      minute_rotate_fields = ю [ short 'M', long "rotate-by-minute"
                               , long "minute-rotate"
                               , help "rotate log files every minute"
                               ]
      second_rotate_fields = ю [ short 'S', long "rotate-by-second"
                               , long "second-rotate"
                               , help "rotate log files every second"
                               ]

  in  Options ⊳ argument str arg_meta
              ⊵ flag CompressPzstd NoCompress
                     (ю [ short 'N' ,long "no-compress"
                        , help "do not compress old logs" ])
              ⊵ file_perm_option
              ⊵ max_files_option
              ⊵ flag DoTimeStamp NoTimeStamp
                     (ю [ short 't', long "no-timestamp", long "no-ts"
                        , help "do not prepend each line with a timestamp" ])
              ⊵ choice [ SizeRotate ⊳ max_size_option
                       , flag' DayRotate    day_rotate_fields
                       , flag' HourRotate   hour_rotate_fields
                       , flag' MinuteRotate minute_rotate_fields
                       , flag' SecondRotate second_rotate_fields
                       ]

-- main ----------------------------------------------------

{-| read a single line, return it; return `Nothing` at EOF, throw any other
    errors -}
doOneLine ∷ ∀ ε μ . (MonadIO μ, AsIOError ε, MonadError ε μ) => Handle → μ (𝕄 𝕋)
doOneLine h =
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
  opts ← parseOpts (progDesc "write to logs") (parseOptions ⊴ helper)
  let я = ԙ @FPathIOError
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

      ftropt         ∷ TimeFilenameGenerator UTCTime
                     → FileTimeRotatorOptions UTCTime
      ftropt tfngen  = new (fn ⊣ dirname,
                            mkGlobRegex (toString (basename fn) ◇ "-*"), tfngen)
                         & compressorMay ⊢ compressor
                         & fileMode ⊢ (opts ⊣ fileMode)
                         & maxFiles ⊢ (opts ⊣ maxFiles)

      logRender ∷ ∀ α σ μ .
                  (MonadIO μ,MonadMask μ,HasCompressorThreadMay σ,Default σ) =>
                  (𝕄 σ → SimpleDocStream AnsiStyle → 𝕋 → IO (Handle, σ))
                → LoggingT (Log ()) μ α → μ α
      logRender rt = fst ⩺ logToFiles' def 𝓝 log_renderers log_transformers rt

      roti ∷ ∀ α μ . (MonadIO μ, MonadMask μ) => LoggingT (Log ()) μ α → μ α
      roti = case _rotateType opts of
               SizeRotate max_file_size →
                 let fsr_opts =
                       new (opts ⊣ maxFiles) & compressorMay ⊢ compressor
                                             & maxFileSize   ⊢ max_file_size
                 in  logRender (fileSizeRotator fsr_opts fn)
               DayRotate  →
                 let ftr_opts = ftropt dayFilenameGenerator
                 in  logRender (fileTimeRotator ftr_opts (snd $ fn ⊣ dirfile))
               HourRotate  →
                 let ftr_opts = ftropt hourFilenameGenerator
                 in  logRender (fileTimeRotator ftr_opts (snd $ fn ⊣ dirfile))
               MinuteRotate  →
                 let ftr_opts = ftropt minuteFilenameGenerator
                 in  logRender (fileTimeRotator ftr_opts (snd $ fn ⊣ dirfile))
               SecondRotate  →
                 let ftr_opts = ftropt secondFilenameGenerator
                 in  logRender (fileTimeRotator ftr_opts (snd $ fn ⊣ dirfile))

  roti $ ѥ (doManyLines @IOError stdin) ≫ \ case
          𝓡 () → return ()
          𝓛 e  → errT @() $ [fmt|%T|] e

-- that's all, folks! ----------------------------
