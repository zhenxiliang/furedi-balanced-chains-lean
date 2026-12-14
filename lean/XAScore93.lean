import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound93 : CardTest 93 46 40 := by decide +kernel

theorem bound95 : CardTest 95 47 41 := by decide +kernel

theorem bound97 : CardTest 97 48 42 := by decide +kernel

theorem bound99 : CardTest 99 49 43 := by decide +kernel

end Furedi.Outer
