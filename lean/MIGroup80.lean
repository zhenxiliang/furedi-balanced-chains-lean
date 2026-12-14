import MIPart80
import MIPart81
import MIPart82
import MIPart83
import MIPart84
import MIPart85
import MIPart86
import MIPart87
import MIPart88
import MIPart89
import MIPart90
import MIPart91
import MIPart92
import MIPart93
import MIPart94
import MIPart95
import MIPart96
import MIPart97
import MIPart98
import MIPart99

namespace Furedi.Outer.Design.Middle
set_option maxHeartbeats 2000000
theorem cover80 (h : ℕ) (lo : 80≤h) (hi : h≤99) : Confirm h := by
  interval_cases h
  · exact height80
  · exact height81
  · exact height82
  · exact height83
  · exact height84
  · exact height85
  · exact height86
  · exact height87
  · exact height88
  · exact height89
  · exact height90
  · exact height91
  · exact height92
  · exact height93
  · exact height94
  · exact height95
  · exact height96
  · exact height97
  · exact height98
  · exact height99

end Furedi.Outer.Design.Middle
