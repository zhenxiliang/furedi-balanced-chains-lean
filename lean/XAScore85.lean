import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound85 : CardTest 85 42 37 := by decide +kernel

theorem bound87 : CardTest 87 43 38 := by decide +kernel

theorem bound89 : CardTest 89 44 39 := by decide +kernel

theorem bound91 : CardTest 91 45 39 := by decide +kernel

end Furedi.Outer
