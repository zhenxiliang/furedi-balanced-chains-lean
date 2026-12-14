import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound77 : CardTest 77 38 33 := by decide +kernel

theorem bound79 : CardTest 79 39 34 := by decide +kernel

theorem bound81 : CardTest 81 40 35 := by decide +kernel

theorem bound83 : CardTest 83 41 36 := by decide +kernel

end Furedi.Outer
