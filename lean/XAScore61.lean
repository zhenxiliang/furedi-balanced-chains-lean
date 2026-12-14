import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound61 : CardTest 61 30 26 := by decide +kernel

theorem bound63 : CardTest 63 31 26 := by decide +kernel

theorem bound65 : CardTest 65 32 27 := by decide +kernel

theorem bound67 : CardTest 67 33 28 := by decide +kernel

end Furedi.Outer
