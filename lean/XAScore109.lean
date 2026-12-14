import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound109 : CardTest 109 54 48 := by decide +kernel

theorem bound111 : CardTest 111 55 49 := by decide +kernel

theorem bound113 : CardTest 113 56 50 := by decide +kernel

theorem bound115 : CardTest 115 57 51 := by decide +kernel

end Furedi.Outer
