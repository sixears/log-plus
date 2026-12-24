module T.LogPlus
  ( tests )
where

import Base1T

-- base --------------------------------

import System.IO  ( stderr )

-- tasty -------------------------------

import Test.Tasty  ( DependencyType( AllSucceed ), dependentTestGroup )

------------------------------------------------------------
--                     local imports                      --
------------------------------------------------------------

import qualified  LogPlus.EMonad
import qualified  LogPlus.T.LogRenderOpts
import qualified  LogPlus.T.FileSizeRotator
import qualified  LogPlus.T.FileTimeRotator
import qualified  LogPlus.T.LogRender

import LogPlus  ( logToStderr, logToTTY, logToTTYPlain )

import LogPlus.CallStackOption  ( CallStackOption( CallStackHead, NoCallStack ) )

import LogPlus.T.TestData  ( _log0io )

--------------------------------------------------------------------------------
--                                   tests                                    --
--------------------------------------------------------------------------------

tests_ ∷ [TestTree]
tests_ = [ LogPlus.EMonad.tests
         , LogPlus.T.LogRenderOpts.tests
         , LogPlus.T.LogRender.tests
         ]

all_tests_ ∷ [TestTree]
all_tests_ = tests_
           ◇ [ -- these tests are very timing-specific, I haven't
               -- worked out the detail, so only run them within
               -- ghci; compiled into (say) log-test.hs they will
               -- likely fail
               LogPlus.T.FileSizeRotator.tests
             , LogPlus.T.FileTimeRotator.tests
             ]


tests ∷ TestTree
tests = dependentTestGroup "Log" AllSucceed tests_

all_tests ∷ TestTree
all_tests = dependentTestGroup "Log" AllSucceed all_tests_

----------------------------------------

_test ∷ IO ExitCode
_test = runTestTree all_tests

--------------------

_tests ∷ String → IO ExitCode
_tests = runTestsP all_tests

_testr ∷ String → ℕ → IO ExitCode
_testr = runTestsReplay all_tests

----------------------------------------

{-| manual tests - run these by hand, there is no automated testing option for
    these -}
_testm ∷ IO ()
_testm = do
  logToStderr   NoCallStack   []        _log0io
  logToTTYPlain               [] stderr _log0io
  logToTTY      NoCallStack   [] stderr _log0io
  logToTTY      CallStackHead [] stderr _log0io
  logToTTY      CallStackHead [] stderr _log0io

-- that's all, folks! ----------------------------------------------------------
