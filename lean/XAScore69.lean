import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound69 : CardTest 69 34 29 := by decide +kernel

theorem bound71 : CardTest 71 35 30 := by decide +kernel

theorem bound73 : CardTest 73 36 31 := by decide +kernel

theorem bound75 : CardTest 75 37 32 := by decide +kernel

end Furedi.Outer
