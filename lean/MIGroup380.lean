import MIPart380
import MIPart381
import MIPart382
import MIPart383
import MIPart384
import MIPart385
import MIPart386
import MIPart387
import MIPart388
import MIPart389
import MIPart390
import MIPart391
import MIPart392
import MIPart393
import MIPart394
import MIPart395
import MIPart396
import MIPart397
import MIPart398
import MIPart399

namespace Furedi.Outer.Design.Middle
set_option maxHeartbeats 2000000
theorem cover380 (h : ℕ) (lo : 380≤h) (hi : h≤399) : Confirm h := by
  interval_cases h
  · exact height380
  · exact height381
  · exact height382
  · exact height383
  · exact height384
  · exact height385
  · exact height386
  · exact height387
  · exact height388
  · exact height389
  · exact height390
  · exact height391
  · exact height392
  · exact height393
  · exact height394
  · exact height395
  · exact height396
  · exact height397
  · exact height398
  · exact height399

end Furedi.Outer.Design.Middle
