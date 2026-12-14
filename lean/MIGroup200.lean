import MIPart200
import MIPart201
import MIPart202
import MIPart203
import MIPart204
import MIPart205
import MIPart206
import MIPart207
import MIPart208
import MIPart209
import MIPart210
import MIPart211
import MIPart212
import MIPart213
import MIPart214
import MIPart215
import MIPart216
import MIPart217
import MIPart218
import MIPart219

namespace Furedi.Outer.Design.Middle
set_option maxHeartbeats 2000000
theorem cover200 (h : ℕ) (lo : 200≤h) (hi : h≤219) : Confirm h := by
  interval_cases h
  · exact height200
  · exact height201
  · exact height202
  · exact height203
  · exact height204
  · exact height205
  · exact height206
  · exact height207
  · exact height208
  · exact height209
  · exact height210
  · exact height211
  · exact height212
  · exact height213
  · exact height214
  · exact height215
  · exact height216
  · exact height217
  · exact height218
  · exact height219

end Furedi.Outer.Design.Middle
