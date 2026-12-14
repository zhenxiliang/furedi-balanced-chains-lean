import MIPart100
import MIPart101
import MIPart102
import MIPart103
import MIPart104
import MIPart105
import MIPart106
import MIPart107
import MIPart108
import MIPart109
import MIPart110
import MIPart111
import MIPart112
import MIPart113
import MIPart114
import MIPart115
import MIPart116
import MIPart117
import MIPart118
import MIPart119

namespace Furedi.Outer.Design.Middle
set_option maxHeartbeats 2000000
theorem cover100 (h : ℕ) (lo : 100≤h) (hi : h≤119) : Confirm h := by
  interval_cases h
  · exact height100
  · exact height101
  · exact height102
  · exact height103
  · exact height104
  · exact height105
  · exact height106
  · exact height107
  · exact height108
  · exact height109
  · exact height110
  · exact height111
  · exact height112
  · exact height113
  · exact height114
  · exact height115
  · exact height116
  · exact height117
  · exact height118
  · exact height119

end Furedi.Outer.Design.Middle
