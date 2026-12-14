import FTLocal121
import FTLocal141
import FTLocal161
import FTLocal181
import FTLocal201
import FTLocal221
import FTLocal241
import FTLocal261

/-! The first interval of explicit stocks requires no transfers. -/
namespace Furedi.Outer.FiniteTable
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem small_by_half {m : ℕ} (lo : 60 ≤ m) (hi : m ≤ 138) :
    Solved (2*m+1) := by
  interval_cases m
  · exact dim121
  · exact dim123
  · exact dim125
  · exact dim127
  · exact dim129
  · exact dim131
  · exact dim133
  · exact dim135
  · exact dim137
  · exact dim139
  · exact dim141
  · exact dim143
  · exact dim145
  · exact dim147
  · exact dim149
  · exact dim151
  · exact dim153
  · exact dim155
  · exact dim157
  · exact dim159
  · exact dim161
  · exact dim163
  · exact dim165
  · exact dim167
  · exact dim169
  · exact dim171
  · exact dim173
  · exact dim175
  · exact dim177
  · exact dim179
  · exact dim181
  · exact dim183
  · exact dim185
  · exact dim187
  · exact dim189
  · exact dim191
  · exact dim193
  · exact dim195
  · exact dim197
  · exact dim199
  · exact dim201
  · exact dim203
  · exact dim205
  · exact dim207
  · exact dim209
  · exact dim211
  · exact dim213
  · exact dim215
  · exact dim217
  · exact dim219
  · exact dim221
  · exact dim223
  · exact dim225
  · exact dim227
  · exact dim229
  · exact dim231
  · exact dim233
  · exact dim235
  · exact dim237
  · exact dim239
  · exact dim241
  · exact dim243
  · exact dim245
  · exact dim247
  · exact dim249
  · exact dim251
  · exact dim253
  · exact dim255
  · exact dim257
  · exact dim259
  · exact dim261
  · exact dim263
  · exact dim265
  · exact dim267
  · exact dim269
  · exact dim271
  · exact dim273
  · exact dim275
  · exact dim277

theorem small_odd {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 277) (odd : n%2 = 1) :
    Solved n := by
  have a := small_by_half (m:=n/2) (by omega) (by omega)
  rwa [show 2*(n/2)+1=n by omega] at a

theorem small_minimum {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 278) : BalancedMin n := by
  rcases Nat.mod_two_eq_zero_or_one n with e|e
  · have a := (small_odd (n:=n-1) (by omega) (by omega) (by omega)).minimum
    rw [show n-1 = 2*(n/2-1)+1 by omega] at a
    have b := BalancedMin.even a
    rwa [show 2*(n/2-1)+2=n by omega] at b
  exact (small_odd lo (by omega) e).minimum

end Furedi.Outer.FiniteTable
