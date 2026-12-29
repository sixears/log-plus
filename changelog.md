1.0.0.0 2026-12-29
==================
- export LogPlus.CallStackOption, LogPlus.ToDoc_
- increment major number as I moved, e.g., Log -> LogPlus (shoulda done this
  before)

0.0.6.0 2026-12-29
==================
- add file rotation by time and/or size
- + `logit`

0.0.5.0 2026-09-06
==================
- incomplete implementation of file rotation

0.0.4.5 2025-12-05
==================
- updated call to formatUTCYDoW for tfmt 0.3.1.0

0.0.4.4 2022-04-07
==================
- updated dependencies

0.0.4.3 2022-04-06
==================
- upgrade monadio-plus to 2.3.0.0

0.0.4.2 2022-04-05
==================
- upgrade monadio-plus to 2.2.0.0

0.0.4.1 2022-04-04
==================
- upgrade dependencies; particularly monadio-plus to 2.1.0.0

0.0.4.0 2022-02-10
==================
- add Log.LogEntry.simpleDoc (for testing)

0.0.3.1 2021-10-13
==================
- upgrade dependencies

0.0.3.0 2021-07-10
==================
- NFData instances of Log, LogEntry

0.0.2.2 2021-04-30
==================
- use has-callstack in place of inbuilt HasCallstack (also, %k from tfmt)

0.0.2.1 2021-02-20
==================
- use monadio-plus 1.1.0.0

0.0.2.0 2020-02-07
==================
- Add logIOL*, because later splitting of the log from the IO is hard/impossible

0.0.1.0 2019-09-18
==================
- Log, Log.HasCallStack, Log.HasSeverity, Log.HasUTCTime, Log.LogEntry,
  Log.LogRenderOpts, Log.Render
