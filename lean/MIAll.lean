import MIGroup40
import MIGroup60
import MIGroup80
import MIGroup100
import MIGroup120
import MIGroup140
import MIGroup160
import MIGroup180
import MIGroup200
import MIGroup220
import MIGroup240
import MIGroup260
import MIGroup280
import MIGroup300
import MIGroup320
import MIGroup340
import MIGroup360
import MIGroup380

namespace Furedi.Outer.Design.Middle
set_option maxHeartbeats 3000000
theorem complete (h : ℕ) (lo : 40≤h) (hi : h<400) : Confirm h := by
  by_cases k40 : h≤59
  · exact cover40 h (by omega) k40
  by_cases k60 : h≤79
  · exact cover60 h (by omega) k60
  by_cases k80 : h≤99
  · exact cover80 h (by omega) k80
  by_cases k100 : h≤119
  · exact cover100 h (by omega) k100
  by_cases k120 : h≤139
  · exact cover120 h (by omega) k120
  by_cases k140 : h≤159
  · exact cover140 h (by omega) k140
  by_cases k160 : h≤179
  · exact cover160 h (by omega) k160
  by_cases k180 : h≤199
  · exact cover180 h (by omega) k180
  by_cases k200 : h≤219
  · exact cover200 h (by omega) k200
  by_cases k220 : h≤239
  · exact cover220 h (by omega) k220
  by_cases k240 : h≤259
  · exact cover240 h (by omega) k240
  by_cases k260 : h≤279
  · exact cover260 h (by omega) k260
  by_cases k280 : h≤299
  · exact cover280 h (by omega) k280
  by_cases k300 : h≤319
  · exact cover300 h (by omega) k300
  by_cases k320 : h≤339
  · exact cover320 h (by omega) k320
  by_cases k340 : h≤359
  · exact cover340 h (by omega) k340
  by_cases k360 : h≤379
  · exact cover360 h (by omega) k360
  exact cover380 h (by omega) (by omega)

end Furedi.Outer.Design.Middle
