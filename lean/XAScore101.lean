import XAMetric
namespace Furedi.Outer
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem bound101 : CardTest 101 50 44 := by decide +kernel

theorem bound103 : CardTest 103 51 45 := by decide +kernel

theorem bound105 : CardTest 105 52 46 := by decide +kernel

theorem bound107 : CardTest 107 53 47 := by decide +kernel

end Furedi.Outer
