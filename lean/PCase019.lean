import PTest

/-! A finite collection of rank and demand intervals. All comparisons
are recomputed within the Lean kernel by the last three checks below. -/
namespace Furedi.Outer.Design.Panels.Map
set_option maxRecDepth 140000
set_option maxHeartbeats 200000000
set_option Elab.async false

private def panelData : Panels.Map where
  panel := ⟨2501,9999,0,500000,false⟩
  pieces := 0
  x := 1198
  y := 8832
  low := ⟨500,40,[
    ⟨0,41,1100,1521⟩,
    ⟨24,69,1100,1681⟩,
    ⟨52,97,1447,1829⟩,
    ⟨80,125,1614,1966⟩,
    ⟨108,153,1767,2096⟩,
    ⟨136,181,1909,2220⟩,
    ⟨165,210,2042,2338⟩,
    ⟨193,238,2169,2451⟩,
    ⟨221,266,2289,2561⟩,
    ⟨249,295,2405,2667⟩,
    ⟨278,323,2517,2770⟩,
    ⟨306,352,2625,2871⟩,
    ⟨335,380,2730,2969⟩,
    ⟨363,409,2832,3065⟩,
    ⟨392,437,2931,3160⟩,
    ⟨421,466,3029,3252⟩,
    ⟨449,495,3124,3344⟩,
    ⟨478,524,3218,3433⟩,
    ⟨507,553,3310,3522⟩,
    ⟨536,582,3401,3610⟩,
    ⟨565,611,3490,3696⟩,
    ⟨594,640,3579,3782⟩,
    ⟨623,669,3666,3867⟩,
    ⟨652,698,3752,3951⟩,
    ⟨681,727,3838,4035⟩,
    ⟨710,757,3923,4118⟩,
    ⟨739,786,4007,4201⟩,
    ⟨769,816,4091,4283⟩,
    ⟨798,845,4174,4365⟩,
    ⟨828,875,4257,4447⟩,
    ⟨857,904,4340,4529⟩,
    ⟨887,934,4422,4610⟩,
    ⟨917,964,4504,4692⟩,
    ⟨946,994,4586,4773⟩,
    ⟨976,1024,4668,4855⟩,
    ⟨1006,1054,4750,4937⟩,
    ⟨1036,1084,4832,5019⟩,
    ⟨1066,1300,4915,5101⟩,
    ⟨1096,1300,4997,5184⟩,
    ⟨1100,1300,5080,5267⟩,
    ⟨1100,1300,5163,5332⟩,
    ⟨1100,1300,5247,5332⟩]⟩
  high := ⟨500,25,[
    ⟨8740,9472,5287,5416⟩,
    ⟨9374,9702,5371,5501⟩,
    ⟨9638,9882,5456,5586⟩,
    ⟨9832,10034,5542,5673⟩,
    ⟨9992,10186,5628,5760⟩,
    ⟨10142,10344,5716,5849⟩,
    ⟨10300,10508,5805,5939⟩,
    ⟨10462,10680,5895,6030⟩,
    ⟨10634,10862,5986,6123⟩,
    ⟨10812,11052,6079,6218⟩,
    ⟨11002,11254,6174,6315⟩,
    ⟨11202,11468,6270,6414⟩,
    ⟨11412,11696,6369,6515⟩,
    ⟨11638,11942,6471,6620⟩,
    ⟨11880,12206,6575,6728⟩,
    ⟨12140,12492,6683,6840⟩,
    ⟨12422,12808,6794,6957⟩,
    ⟨12732,13158,6911,7080⟩,
    ⟨13074,13552,7033,7210⟩,
    ⟨13458,14004,7161,7349⟩,
    ⟨13898,14538,7298,7499⟩,
    ⟨14414,15192,7447,7666⟩,
    ⟨15040,16048,7610,7856⟩,
    ⟨15848,17312,7795,8089⟩,
    ⟨17002,19972,8017,8428⟩,
    ⟨19166,30001,8323,8930⟩]⟩
  bins := [
    ⟨0,2193,6515⟩,
    ⟨2193,2649,6957⟩,
    ⟨2649,2900,7210⟩,
    ⟨2900,3314,7856⟩,
    ⟨3314,3614,8461⟩,
    ⟨3614,3770,8930⟩,
    ⟨3770,4496,8930⟩,
    ⟨4496,4600,9465⟩]

private theorem low_verified : panelData.low.admitted panelData.model.rawL panelData.model.goalL
    (-panelData.model.au-Chart.unitError) (-panelData.model.al) := by decide +kernel

private theorem high_verified : panelData.high.admitted panelData.model.rawH panelData.model.goalH
    (panelData.model.bl-Chart.unitError) panelData.model.bu := by decide +kernel

private theorem volumes_verified : panelData.table.general := by decide +kernel

theorem PCase019_pass : Proves false 2501 9999 0 500000 := by
  refine panelData.proves (by decide) (by decide) ?_
  rw [passes,Chart.Case.covers,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨by decide,⟨low_verified,high_verified⟩,volumes_verified⟩

end Furedi.Outer.Design.Panels.Map
