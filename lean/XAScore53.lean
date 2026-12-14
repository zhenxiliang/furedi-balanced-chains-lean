import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound53 : CardTest 53 26 22 := by decide +kernel

theorem bound55 : CardTest 55 27 23 := by decide +kernel

theorem bound57 : CardTest 57 28 24 := by decide +kernel

theorem bound59 : CardTest 59 29 25 := by decide +kernel

end Furedi.Outer
