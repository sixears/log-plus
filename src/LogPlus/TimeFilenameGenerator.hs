module LogPlus.TimeFilenameGenerator
  ( TimeFilenameGenerator, TimeFnGen, dayFilenameGenerator
  , hourFilenameGenerator, minuteFilenameGenerator, secondFilenameGenerator )
where

import Base1T

-- base-plus ---------------------------

import BasePlus.New  ( New( new ) )

-- fpath -------------------------------

import FPath.Parseable      ( __parseS__ )
import FPath.PathComponent  ( PathComponent )

-- time --------------------------------

import Data.Time.Format  ( FormatTime, defaultTimeLocale, formatTime )

------------------------------------------------------------
--                     local imports                      --
------------------------------------------------------------

import LogPlus.FilenameGenerator  ( FilenameGenerator( filenameGenerator ) )

--------------------------------------------------------------------------------

type TimeFnGen τ = PathComponent → τ → PathComponent

data TimeFilenameGenerator τ =
  TimeFilenameGenerator
    { _tfg_name ∷ 𝕊 -- ^ just for `Show`
    , _tfg_fngen ∷ TimeFnGen τ }

----------

instance Show (TimeFilenameGenerator τ) where
  show = _tfg_name

----------

instance New (TimeFilenameGenerator τ) (𝕊, TimeFnGen τ) where
  new (s,g) = TimeFilenameGenerator s g

----------

instance FilenameGenerator (TimeFilenameGenerator τ) (TimeFnGen τ) where
  filenameGenerator = _tfg_fngen

------------------------------------------------------------

{-| A simple filename generator, which adds the date to the end of a filename.
    The first argument is a time format, suitable for `formatTime`; the second
    is just a display value used for `Show`.
 -}
fmtFilenameGenerator ∷ ∀ τ . (FormatTime τ,Show τ)=> 𝕊→𝕊→TimeFilenameGenerator τ
fmtFilenameGenerator fmt_ name =
  let formatTme  = formatTime defaultTimeLocale fmt_
      pcDate      = __parseS__ ∘ formatTme
      pcGen pc_ d = pc_ ◇ pcDate d
  in  new @(TimeFilenameGenerator τ) @(𝕊,TimeFnGen τ) (name,pcGen)

------------------------------------------------------------

{-| a simple time generator, which adds the date to the end of a filename -}
dayFilenameGenerator ∷ ∀ τ . (FormatTime τ, Show τ) => TimeFilenameGenerator τ
dayFilenameGenerator = fmtFilenameGenerator "-%Y-%m-%d" "dayFilenameGenerator"

------------------------------------------------------------

{-| a simple time generator, which adds the date & hour to the end of a filename
 -}
hourFilenameGenerator ∷ ∀ τ . (FormatTime τ, Show τ) => TimeFilenameGenerator τ
hourFilenameGenerator =
  fmtFilenameGenerator "-%Y-%m-%dZ%H" "hourFilenameGenerator"

------------------------------------------------------------

{-| a simple time generator, which adds date, hour & minute to the end of a
    filename
 -}
minuteFilenameGenerator ∷ ∀ τ . (FormatTime τ, Show τ) => TimeFilenameGenerator τ
minuteFilenameGenerator =
  fmtFilenameGenerator "-%Y-%m-%dZ%H:%M" "minuteFilenameGenerator"

------------------------------------------------------------

{-| a simple time generator, which adds date, hour & minute to the end of a
    filename
 -}
secondFilenameGenerator ∷ ∀ τ . (FormatTime τ, Show τ) => TimeFilenameGenerator τ
secondFilenameGenerator =
  fmtFilenameGenerator "-%Y-%m-%dZ%H:%M:%S" "secondFilenameGenerator"

-- that's all, folks! ----------------------------------------------------------
