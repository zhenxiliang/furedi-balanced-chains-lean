import MIPart300
import MIPart301
import MIPart302
import MIPart303
import MIPart304
import MIPart305
import MIPart306
import MIPart307
import MIPart308
import MIPart309
import MIPart310
import MIPart311
import MIPart312
import MIPart313
import MIPart314
import MIPart315
import MIPart316
import MIPart317
import MIPart318
import MIPart319

namespace Furedi.Outer.Design.Middle
set_option maxHeartbeats 2000000
theorem cover300 (h : ℕ) (lo : 300≤h) (hi : h≤319) : Confirm h := by
  interval_cases h
  · exact height300
  · exact height301
  · exact height302
  · exact height303
  · exact height304
  · exact height305
  · exact height306
  · exact height307
  · exact height308
  · exact height309
  · exact height310
  · exact height311
  · exact height312
  · exact height313
  · exact height314
  · exact height315
  · exact height316
  · exact height317
  · exact height318
  · exact height319

end Furedi.Outer.Design.Middle
