import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound117 : CardTest 117 58 52 := by decide +kernel

theorem bound119 : CardTest 119 59 53 := by decide +kernel

end Furedi.Outer
