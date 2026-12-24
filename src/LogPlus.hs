module LogPlus
  ( Log, WithLog, WithLogIO

  , emergency, alert, critical, err, warn, notice, info, debug
  , emergency', alert', critical', err', warn', notice', info', debug'
  , emergencyT, alertT, criticalT, errT, warnT, noticeT, infoT, debugT

  , fromList
  , log, logMsg, log', logMsg', logT, logMsgT, logT', logMsgT'
  , logIO, logIO', logIOT
  , logIOL, logIOL', logIOLT
  , logToFD', logToFD, logToFile, logToFiles, logToFiles'
  , logToFileHandleNoAdornments
  , logToStderr, logToStderr'
  , logFilter, mapLog, mapLogE
  , logToTTY, logToTTYPlain
  )
where

import Base1T  hiding  ( toList )

import Debug.Trace  ( trace, traceShow )

-- base --------------------------------

import qualified  Data.Foldable  as  Foldable

import Control.Concurrent.MVar  ( MVar, tryReadMVar, newEmptyMVar, newMVar
                                , readMVar, swapMVar )
import Data.List.NonEmpty       ( nonEmpty )
import Data.Maybe               ( catMaybes, isNothing )
import GHC.Exts                 ( IsList( toList ) )
import System.IO                ( Handle, hFlush, hIsTerminalDevice, stderr )

-- base-plus ---------------------------

import BasePlus.Async  ( HasAsync( waitAsync ) )
import BasePlus.Maybe  ( whenJust )
import BasePlus.New    ( New( new ) )

-- dlist -------------------------------

import Data.DList  ( DList, singleton )

-- exceptions --------------------------

import Control.Monad.Catch  ( MonadMask )

-- logging-effect ----------------------

import Control.Monad.Log  ( BatchingOptions( BatchingOptions, blockWhenFull
                                           , flushMaxDelay, flushMaxQueueSize )
                          , Handler, LoggingT
                          , Severity( Critical, Emergency, Error, Alert, Warning
                                    , Notice, Informational, Debug )
                          , logMessage, runLoggingT, withBatchedHandler
                          )

-- mono-traversable --------------------

import Data.MonoTraversable  ( MonoFoldable( otoList ) )

-- prettyprinter -----------------------

import qualified  Prettyprinter.Render.Text  as  RenderText

import Prettyprinter  ( Doc
                      , LayoutOptions( LayoutOptions )
                      , PageWidth( AvailablePerLine, Unbounded )
                      , SimpleDocStream( SEmpty )
                      , layoutPretty, line', vsep
                      )

-- prettyprinter-ansi-terminal ---------

import qualified  Prettyprinter.Render.Terminal  as  RenderTerminal
import Prettyprinter.Render.Terminal  ( AnsiStyle )

-- terminal-size -----------------------

import qualified  System.Console.Terminal.Size  as  TerminalSize

-- text --------------------------------

import Data.Text.Lazy qualified

import Data.Text.IO  ( hPutStr, hPutStrLn )

-- time --------------------------------

import Data.Time.Clock  ( getCurrentTime )

------------------------------------------------------------
--                     local imports                       -
------------------------------------------------------------

import LogPlus.CallStackOption    ( CallStackOption, stdRenderers)
import LogPlus.CompressorThread   ( HasCompressorThreadMay(compressorThreadMay))
import LogPlus.BatchingOptions    ( fileBatchingOptions, ttyBatchingOptions )
import LogPlus.Log                ( Log, WithLog, WithLogIO, WithLogIOL
                                  , mapLog, mapLogE )
import LogPlus.LogEntry           ( LogEntry, logEntry )
import LogPlus.LogRender          ( renderMapLog' )
import LogPlus.LogRenderOpts      ( LogR, LogRenderOpts
                                  , logRenderOpts', lroRenderer, lroWidth )

import LogPlus.LogTransformer     ( LogTransformer )
import LogPlus.ToDoc_             ( ToDoc_( toDoc_ ) )

--------------------------------------------------------------------------------

{-| Log with a timestamp, thus causing IO.  This version keeps IO & logging as
    split monads, because once joined, the only way to split them is to run
    the logging.
-}
logIOL ∷ ∀ ρ ω μ η . (WithLogIOL ω μ η, ToDoc_ ρ) => Severity → ω → ρ → μ (η ())
logIOL sv p txt = do
  -- note that callstack starts here, *including* the call to logIO; this is
  -- deliberate, so that we see where in the code we made the log
  tm ← liftIO getCurrentTime
  return $
    logMessage ∘ new ∘ singleton $ logEntry ?stack (𝓙 tm) sv (toDoc_ txt) p

--------------------

-- We redefine this, rather than simply calling logIOL, so as to not mess with
-- the callstack.
{-| Log with a timestamp, thus causing IO.  This version keeps IO & logging as
    split monads, because once joined, the only way to split them is to run
    the logging. -}
logIOL' ∷ ∀ ρ ω μ η . (WithLogIOL ω μ η, ToDoc_ ρ, Default ω) =>
           Severity → ρ → μ (η ())
logIOL' sv txt = do
  tm ← liftIO getCurrentTime
  return $
    logMessage ∘ new @(Log ω) @(DList (LogEntry ω)) ∘ singleton $
      logEntry ?stack (𝓙 tm) sv (toDoc_ txt) def

--------------------

-- We redefine this, rather than simply calling logIOL, so as to not mess with
-- the callstack.
{-| log `Text` with a timestamp, thus causing IO -}
logIOLT ∷ ∀ ω μ η . (WithLogIOL ω μ η, Default ω) => Severity → 𝕋 → μ (η ())
logIOLT sv txt = do
  tm ← liftIO getCurrentTime
  return $
    logMessage ∘ new @(Log ω) @(DList (LogEntry ω)) ∘ singleton $
      logEntry ?stack (𝓙 tm) sv (toDoc_ txt) def

----------------------------------------

{-| log with a timestamp, thus causing IO -}
logIO ∷ ∀ ρ ω μ . (WithLogIO ω μ, ToDoc_ ρ) => Severity → ω → ρ → μ ()
logIO sv p txt = do
  -- note that callstack starts here, *including* the call to logIO; this is
  -- deliberate, so that we see where in the code we made the log
  tm ← liftIO getCurrentTime
  logMessage ∘ new ∘ singleton $ logEntry ?stack (𝓙 tm) sv (toDoc_ txt) p

--------------------

-- We redefine this, rather than simply calling logIO, so as to not mess with
-- the callstack.
{-| log with a timestamp, thus causing IO -}
logIO' ∷ ∀ ρ ω μ . (WithLogIO ω μ, ToDoc_ ρ, Default ω) => Severity → ρ → μ ()
logIO' sv txt = do
  tm ← liftIO getCurrentTime
  logMessage ∘ new @(Log ω) @(DList (LogEntry ω)) ∘ singleton $
      logEntry ?stack (𝓙 tm) sv (toDoc_ txt) def

----------------------------------------

-- We redefine this, rather than simply calling logIO, so as to not mess with
-- the callstack.
{-| log `Text` with a timestamp, thus causing IO -}
logIOT ∷ ∀ ω μ . (WithLogIO ω μ, Default ω) => Severity → 𝕋 → μ ()
logIOT sv txt = do
  tm ← liftIO getCurrentTime
  logMessage ∘ new @(Log ω) @(DList (LogEntry ω)) ∘ singleton $
      logEntry ?stack (𝓙 tm) sv (toDoc_ txt) def

----------------------------------------

{-| log with no IO, thus no timestamp -}
log ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => Severity → ω → ρ → η ()
log sv p txt =
  logMessage ∘ new ∘ singleton $ logEntry ?stack 𝓝 sv (toDoc_ txt) p

----------

{-| alias for `log`, to avoid clashing with `Prelude.log` -}
logMsg ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => Severity → ω → ρ → η ()
logMsg = log

--------------------

{-| `log`, with a default value -}
log' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => Severity → ρ → η ()
log' sv txt = do
  logMessage ∘ new @(Log ω) @(DList (LogEntry ω)) ∘ singleton $
    logEntry ?stack 𝓝 sv (toDoc_ txt) def

----------

{-| alias for `log'`, for consistency with `logMsg` -}
logMsg' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => Severity → ρ → η ()
logMsg' = log'

----------

{-| `log`, with input type fixed to Text to avoid having to specify -}
logT ∷ ∀ ω η . (WithLog ω η) => Severity → ω → 𝕋 → η ()
logT sv p txt =
  logMessage ∘ new ∘ singleton $ logEntry ?stack 𝓝 sv (toDoc_ txt) p

----------

{-| alias for `logT`, for consistency with `logMsg` -}
logMsgT ∷ ∀ ω η . (WithLog ω η) => Severity → ω → 𝕋 → η ()
logMsgT sv p txt =
  logMessage ∘ new ∘ singleton $ logEntry ?stack 𝓝 sv (toDoc_ txt) p

----------

{-| `log'`, with input type fixed to Text to avoid having to specify -}
logT' ∷ ∀ ω η . (WithLog ω η, Default ω) => Severity → 𝕋 → η ()
logT' sv txt =
  logMessage ∘ new @(Log ω) @(DList (LogEntry ω)) ∘ singleton $
    logEntry ?stack 𝓝 sv (toDoc_ txt) def

----------

{-| alias for `logT'`, for consistency with `logMsg`. -}
logMsgT' ∷ ∀ ω η . (WithLog ω η, Default ω) => Severity → 𝕋 → η ()
logMsgT' sv txt =
  logMessage ∘ new @(Log ω) @(DList (LogEntry ω)) ∘ singleton $
    logEntry ?stack 𝓝 sv (toDoc_ txt) def

--------------------

emergency ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
emergency = log Emergency

----------

emergency' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
emergency' = log Emergency def

----------

emergencyT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
emergencyT = emergency'

----------

alert ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
alert = log Alert

----------

alert' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
alert' = log Alert def

----------

alertT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
alertT = alert'

----------

critical ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
critical = log Critical

----------

critical' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
critical' = log Critical def

----------

criticalT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
criticalT = critical'

----------

err ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
err = log Error

----------

err' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
err' = log Error def

----------

errT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
errT = err'

----------

warn ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
warn = log Warning

----------

warn' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
warn' = log Warning def

----------

warnT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
warnT = warn'

----------

notice ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
notice = log Notice

----------

notice' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
notice' = log Notice def

----------

noticeT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
noticeT = notice'

----------

info ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
info = log Informational

----------

info' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
info' = log Informational def

----------

infoT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
infoT = info'

----------

debug ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ) => ω → ρ → η ()
debug = log Debug

----------

debug' ∷ ∀ ω η ρ . (WithLog ω η, ToDoc_ ρ, Default ω) => ρ → η ()
debug' = log Debug def

----------

debugT ∷ ∀ ω η . (WithLog ω η, Default ω) => 𝕋 → η ()
debugT = debug'

----------------------------------------

{-| create a log filter from a predicate, for ease of making `LogTransformer`s -}
logFilter ∷ (LogEntry ω → 𝔹) → LogEntry ω  → [LogEntry ω]
logFilter p le = if p le then [le] else []

------------------------------------------------------------

flusher ∷ ∀ σ ρ ψ μ . (MonadIO μ, Foldable ψ) =>
          (𝕄 σ → 𝕋 → μ (Handle,σ)) -- ^ handle generator
        → MVar σ                   -- ^ incoming handle state
        → (SimpleDocStream ρ → 𝕋)  -- ^ render SimpleDocStream ρ to 𝕋
        → (Handle → 𝕋 → μ ())      -- ^ write messages to log
        → PageWidth
        → ψ (Doc ρ)                -- ^ messages to log
        → μ ()
flusher hgen stvar renderT logit pw messages = traceShow "flusher" $ do
  let layout ∷ Foldable ψ => ψ (Doc π) → SimpleDocStream π
      layout ms = layoutPretty (LayoutOptions pw)
                               (vsep (Foldable.toList ms) ⊕ line')
      sds = layout messages
      t   = renderT sds
  st ← traceShow "flusher: tryReadMVar" $ liftIO $ tryReadMVar stvar
  (h,st') ← traceShow ("flusher: is st empty?", isNothing st) $ hgen st t
  _ ← traceShow "flusher: swapMVar" $ liftIO $ swapMVar stvar st'
  traceShow "flusher: return" $ logit h t

----------------------------------------

{-| Write to an FD with given options, using `withBatchedHandler`. Each log
    entry is vertically separated. -}
withFDHandler ∷ ∀ α σ ρ μ . (MonadIO μ, MonadMask μ) =>
               -- | generate a handle from maybe-state, input docstream/text
               (𝕄 σ → SimpleDocStream ρ → 𝕋 → IO (Handle,σ))
             → (SimpleDocStream ρ → 𝕋) -- ^ render the text from the docstream
             → (Handle → 𝕋 → IO())     -- ^ write the text to the handle
             → PageWidth
             → BatchingOptions
             → 𝕄 σ                     -- ^ incoming state for handle generation
             → (Handler μ (Doc ρ) → μ α) -- A.K.A, (Doc ρ → μ ()) → μ α
               -- ^ how to run the logging, e.g., runLoggingT++ (runs the log,
               --   does the IO)
             → μ (α,σ)

withFDHandler hgen renderT logit pw bopts st handler = traceShow "withFDHandler" $ do
  -- even though this looks like it should happen every time through the loop;
  -- tracing it, it clearly doesn't.  I don't know why, I guess it's something
  -- to do with the construction of monadlog: but I don't seem to need to worry
  -- about the cost of creating new mvars
  traceShow "withFDHandler: newMVar" $ return ()
  stvar ∷ MVar σ ← liftIO $ maybe newEmptyMVar newMVar st
  -- XXX stvar ∷ MVar σ ← liftIO $ newMVar st
  traceShow "withFDHandler: got mvar" $ return ()
  let layout ∷ Foldable ψ => ψ (Doc π) → SimpleDocStream π
      layout ms = layoutPretty (LayoutOptions pw)
                               (vsep (Foldable.toList ms) ⊕ line')

      flush ∷ Foldable ψ => ψ (Doc ρ) → IO ()
      flush ms = traceShow "withFDHandler: flush" $ flusher (\ ṡ t → hgen ṡ (layout ms) t) stvar renderT logit pw ms
  a ← withBatchedHandler bopts flush handler
  traceShow "withFDHandler: readMVar" $ return ()
  st' ← liftIO $ readMVar stvar
  traceShow "withFDHandler: return" $ return (a,st')

----------------------------------------

{-| Write to an FD with given options, immediately (in thread), no batching.
    Each log entry has a newline appended. -}
withSimpleHandler ∷ ∀ ω α ρ μ .
                    MonadIO μ =>
                    (SimpleDocStream ρ → 𝕋)  -- ^ renderT
                  → PageWidth                -- ^ pw
                  → Handle                   -- ^ fd
                  → (Handle → 𝕋 → IO ())     -- ^ hWrite
                  → (LogEntry ω → 𝕄 (Doc ρ)) -- ^ entryToDoc
                  → LoggingT (Log ω) μ α
                  → μ α
withSimpleHandler renderT pw fd hWrite entryToDoc = traceShow "withSimpleHandler" $
  let hPutNewline h = hPutStrLn h ""
      layout = layoutPretty (LayoutOptions pw)
      renderEntry e = traceShow "renderEntry" $
                      let go d = do let sds ∷ SimpleDocStream ρ
                                        sds = layout d
                                    hWrite fd (renderT sds)
                                    hPutNewline fd
                      in  whenJust go (entryToDoc e)
      renderEach l = liftIO $ traceShow "renderEach" $ forM_ (toList l) renderEntry

   in (flip runLoggingT) (renderEach)

----------------------------------------

{-| Write a Log to a filehandle, with given rendering and options.
    The handle is created by a generator function, which may keep state.
-}
logToHandles' ∷ ∀ α σ ρ ω μ  . (MonadIO μ, MonadMask μ) =>
                𝕄 σ
              → (𝕄 σ → SimpleDocStream ρ → 𝕋 → IO (Handle, σ))
                -- ^ handle generator
              → (SimpleDocStream ρ → 𝕋)
              → (LogEntry ω → 𝕄 (Doc ρ)) -- ^ render a LogEntry
              → 𝕄 BatchingOptions
              → PageWidth
              → LoggingT (Log ω) μ α
              → μ (α,σ)

logToHandles' st hgen renderT renderEntry mbopts width io = traceShow "logToHandles'" $ do
  let renderIO ∷ MonadIO μ' => Handle → 𝕋 → μ' ()
      renderIO h t = liftIO $ hPutStr h t ⪼ hFlush h
  -- XXX (fh,ṡṫ) ← liftIO $ hgen st SEmpty ""

  (a,ṣṭ) ← case mbopts of
    𝓝       → do
      let renderDoc ∷ Log ω → 𝕄 (Doc ρ)
          renderDoc =
            vsep ∘ toList ⩺ nonEmpty ∘ catMaybes ∘ fmap renderEntry ∘ otoList

          handler ∷ Handler μ (Doc ρ) → μ α
          handler h  = runLoggingT io (whenJust h ∘ renderDoc)
          bopts = BatchingOptions { flushMaxDelay = 1
                                  , flushMaxQueueSize = 1
                                  , blockWhenFull = 𝓣
                                  }
      -- XXX (fh,ṡṫ) ← liftIO $ hgen st SEmpty ""
      -- XXX (,ṡṫ) ⊳ withSimpleHandler renderT width fh renderIO renderEntry io
      -- XXX withFDHandler hgen renderT renderIO width bopts (𝓙 ṡṫ) handler
      withFDHandler hgen renderT renderIO width bopts st handler
    𝓙 bopts → do
      let renderDoc ∷ Log ω → 𝕄 (Doc ρ)
          renderDoc =
            vsep ∘ toList ⩺ nonEmpty ∘ catMaybes ∘ fmap renderEntry ∘ otoList

          handler ∷ Handler μ (Doc ρ) → μ α
          handler h  = runLoggingT io (whenJust h ∘ renderDoc)
      -- XXX note that fh is unused!  maybe ṡṫ is uninteresting?
      (fh,ṡṫ) ← liftIO $ hgen st SEmpty ""
      withFDHandler hgen renderT renderIO width bopts (𝓙 ṡṫ) handler
  return (a,ṣṭ)

----------------------------------------

{-| Write a Log to a filehandle, with given rendering and options.
    The handle is created by a generator function, which may keep state.
-}
logToHandles ∷ ∀ α σ ρ ω μ  . (MonadIO μ, MonadMask μ) =>
               (𝕄 σ → SimpleDocStream ρ → 𝕋 → IO (Handle, σ))
               -- ^ handle generator
             → (SimpleDocStream ρ → 𝕋)
             → (LogEntry ω → 𝕄 (Doc ρ)) -- ^ render a LogEntry
             → 𝕄 BatchingOptions
             → PageWidth
             → LoggingT (Log ω) μ α
             → μ (α,σ)

logToHandles hgen renderT renderEntry mbopts width io =
  logToHandles' 𝓝 hgen renderT renderEntry mbopts width io

----------------------------------------

{-| simple handle generator for use with logToHandles, that always uses a single
    filehandle -}
staticHandle ∷ ∀ ρ μ . MonadIO μ =>
               Handle → 𝕄 Handle → SimpleDocStream ρ → 𝕋 → μ (Handle,Handle)
staticHandle h _ _ _ = return (h,h)

----------------------------------------

{-| write a log to a filehandle, generated at need, with given options but no
    adornments -}
logToHandlesNoAdornments' ∷ ∀ α ω μ σ . (MonadIO μ, MonadMask μ) =>
                            𝕄 σ
                          → (𝕄 σ→SimpleDocStream AnsiStyle→𝕋→IO (Handle, σ))
                            -- ^ handle generator
                          → 𝕄 BatchingOptions
                          → LogRenderOpts ω
                          → [LogTransformer ω]
                          → LoggingT (Log ω) μ α
                          → μ (α,σ)
logToHandlesNoAdornments' st hgen bopts lro trx io =
  logToHandles' st hgen RenderText.renderStrict
                (renderMapLog' (lroRenderer lro) trx) bopts (lro ⊣ lroWidth) io

----------------------------------------

{-| write a log to a filehandle, generated at need, with given options but no
    adornments -}
logToHandlesNoAdornments ∷ ∀ α ω μ σ . (MonadIO μ, MonadMask μ) =>
                           (𝕄 σ→SimpleDocStream AnsiStyle→𝕋→IO (Handle, σ))
                           -- ^ handle generator
                         → 𝕄 BatchingOptions
                         → LogRenderOpts ω
                         → [LogTransformer ω]
                         → LoggingT (Log ω) μ α
                         → μ (α,σ)
logToHandlesNoAdornments hgen bopts lro trx io =
  logToHandles hgen RenderText.renderStrict
               (renderMapLog' (lroRenderer lro) trx) bopts (lro ⊣ lroWidth) io

--------------------

{-| write a Log to a filehandle, with given options but no adornments -}
logToHandleNoAdornments ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
                          𝕄 BatchingOptions
                        → LogRenderOpts ω
                        → [LogTransformer ω]
                        → Handle
                        → LoggingT (Log ω) μ α
                        → μ α
logToHandleNoAdornments bopts lro trx h =
  fst ⩺ logToHandlesNoAdornments (staticHandle h) bopts lro trx

--------------------

{-| write a Log to a filehandle, with given options and ANSI adornments -}
logToHandleAnsi ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
                  𝕄 BatchingOptions
                → LogRenderOpts ω
                → [LogTransformer ω]
                → Handle
                → LoggingT (Log ω) μ α
                → μ α
logToHandleAnsi bopts lro trx h io =
  let hgen = staticHandle h
      renderT     = Data.Text.Lazy.toStrict ∘ RenderTerminal.renderLazy
      renderEntry = renderMapLog' (lroRenderer lro) trx
      width       = lro ⊣ lroWidth
  in  fst ⊳ logToHandles hgen renderT renderEntry bopts width io

----------------------------------------

{-| log to a regular file, with unbounded width -}
logToFileHandleNoAdornments ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
                              [LogR ω] → [LogTransformer ω] → Handle
                            → LoggingT (Log ω) μ α → μ α
logToFileHandleNoAdornments ls trx =
  let lro = logRenderOpts' ls Unbounded
   in logToHandleNoAdornments (𝓙 fileBatchingOptions) lro trx

--------------------

{-| log to a tty, using current terminal width -}
logToTTY' ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
            [LogR ω] → [LogTransformer ω] → Handle → LoggingT (Log ω) μ α → μ α
logToTTY' ls trx h io = do
  size_ ← liftIO $ TerminalSize.size
  let lro = case size_ of
              𝓙 sz → let width = AvailablePerLine (TerminalSize.width sz) 1.0
                      in logRenderOpts' ls width
              𝓝    → logRenderOpts' ls Unbounded
  logToHandleAnsi (𝓙 ttyBatchingOptions) lro trx h io

--------------------

{-| Log to a file handle; if it looks like a terminal, use Ansi logging and low
    batch time; else go unadorned with higher batch time. -}
logToFD' ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
           [LogR ω] → [LogTransformer ω] → Handle → LoggingT (Log ω) μ α
         → μ α
logToFD' ls trx h io = do
  isatty ← liftIO $ hIsTerminalDevice h
  if isatty
  then logToTTY'  ls trx h io
  else logToFileHandleNoAdornments ls trx h io

----------------------------------------

{-| log to a plain file with given callstack choice, and given annotators -}
logToFile ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
            CallStackOption → [LogTransformer ω] → Handle → LoggingT (Log ω) μ α
          → μ α
logToFile cso trx =
  logToFileHandleNoAdornments (stdRenderers cso) trx

----------------------------------------

-- I did try building this using a State monad (from Control.Monad.State),
-- but underneath all this, Control.Monad.Log's withBatchedHandler requires an
-- IO flusher rather than (say) MonadIO μ; which screws up the typing.  I even
-- tried with AI.
{-| run `io`, logging to rotating files -}
logToFiles' ∷ ∀ α ω μ σ . (MonadIO μ, MonadMask μ, HasCompressorThreadMay σ) =>
              𝕄 σ
            → 𝕄 BatchingOptions
            → [LogR ω]                                               -- ^ trx
            → [LogTransformer ω]                                     -- ^ ls
            → (𝕄 σ → SimpleDocStream AnsiStyle → 𝕋 → IO (Handle, σ))
              -- ^ rt (rotator)
            → LoggingT (Log ω) μ α                                   -- ^ io
            → μ (α,σ)
logToFiles' st batching_opts ls trx rt io = do
 let lro  = logRenderOpts' ls Unbounded
 (r,ṡṫ) ← logToHandlesNoAdornments' st rt batching_opts lro trx io
 -- if there's any compressors running, wait for them
 case ṡṫ ⊣ compressorThreadMay of
   𝓝    → return ()
   𝓙 ct → waitAsync ct
 return (r,ṡṫ)

----------------------------------------

{-| run `io`, logging to rotating files -}
logToFiles ∷ ∀ α ω μ σ . (MonadIO μ, MonadMask μ, HasCompressorThreadMay σ) =>
             [LogR ω]                                               -- ^ trx
           → [LogTransformer ω]                                     -- ^ ls
           → (𝕄 σ → SimpleDocStream AnsiStyle → 𝕋 → IO (Handle, σ))
             -- ^ rt (rotator)
           → LoggingT (Log ω) μ α                                   -- ^ io
           → μ α
logToFiles ls trx rt =
  fst ⩺ logToFiles' 𝓝 (𝓙 fileBatchingOptions) ls trx rt

----------------------------------------

{-| log to a terminal with given callstack choice -}
logToTTY ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
           CallStackOption → [LogTransformer ω] → Handle → LoggingT (Log ω) μ α
         → μ α
logToTTY cso trx = logToTTY' (stdRenderers cso) trx

--------------------

{-| log to a file handle; if it looks like a terminal, use ANSI logging and
    current terminal width; else go unadorned with unbounded width -}
logToFD ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
          CallStackOption → [LogTransformer ω] → Handle → LoggingT (Log ω) μ α
        → μ α
logToFD cso trx h io = do
  isatty ← liftIO $ hIsTerminalDevice h
  if isatty
  then logToTTY  cso trx h io
  else logToFile cso trx h io

----------------------------------------

{- | log to stderr, assuming it's a terminal, with given callstack choice &
     filter -}
logToStderr ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
              CallStackOption → [LogTransformer ω] → LoggingT (Log ω) μ α → μ α
logToStderr cso trx = logToTTY cso trx stderr

--------------------

logToStderr' ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
               [LogR ω] → [LogTransformer ω] → LoggingT (Log ω) μ α → μ α
logToStderr' annos trx = logToTTY' annos trx stderr

----------------------------------------

{-| log to a handle, assuming it's a terminal, with no log decorations -}
logToTTYPlain ∷ ∀ ω α μ . (MonadIO μ, MonadMask μ) =>
                [LogTransformer ω] → Handle → LoggingT (Log ω) μ α → μ α
logToTTYPlain trx = logToTTY' [] trx

-- that's all, folks! ----------------------------------------------------------
