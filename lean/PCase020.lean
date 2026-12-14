import PTest

/-! A finite collection of rank and demand intervals. All comparisons
are recomputed within the Lean kernel by the last three checks below. -/
namespace Furedi.Outer.Design.Panels.Map
set_option maxRecDepth 140000
set_option maxHeartbeats 200000000
set_option Elab.async false

private def panelData : Panels.Map where
  panel := ⟨2501,9999,500000,1000000,true⟩
  pieces := 0
  x := 1200
  y := 8838
  low := ⟨500,40,[
    ⟨0,42,1100,1540⟩,
    ⟨23,70,1100,1699⟩,
    ⟨51,98,1431,1845⟩,
    ⟨79,127,1600,1982⟩,
    ⟨107,155,1754,2111⟩,
    ⟨135,183,1897,2234⟩,
    ⟨163,211,2031,2351⟩,
    ⟨191,239,2158,2464⟩,
    ⟨220,268,2280,2574⟩,
    ⟨248,296,2396,2679⟩,
    ⟨276,325,2508,2782⟩,
    ⟨305,353,2616,2883⟩,
    ⟨333,382,2721,2981⟩,
    ⟨362,410,2824,3077⟩,
    ⟨390,439,2924,3171⟩,
    ⟨419,468,3021,3263⟩,
    ⟨448,497,3117,3354⟩,
    ⟨476,525,3211,3444⟩,
    ⟨505,554,3303,3532⟩,
    ⟨534,583,3394,3620⟩,
    ⟨563,612,3484,3706⟩,
    ⟨592,641,3572,3792⟩,
    ⟨621,670,3660,3877⟩,
    ⟨650,700,3746,3961⟩,
    ⟨679,729,3832,4044⟩,
    ⟨709,758,3917,4127⟩,
    ⟨738,788,4001,4210⟩,
    ⟨767,817,4085,4292⟩,
    ⟨797,847,4169,4374⟩,
    ⟨826,876,4252,4456⟩,
    ⟨856,906,4334,4537⟩,
    ⟨885,936,4417,4619⟩,
    ⟨915,965,4499,4700⟩,
    ⟨945,995,4581,4782⟩,
    ⟨975,1025,4663,4863⟩,
    ⟨1005,1055,4745,4945⟩,
    ⟨1035,1085,4827,5027⟩,
    ⟨1065,1300,4909,5109⟩,
    ⟨1095,1300,4992,5192⟩,
    ⟨1100,1300,5074,5275⟩,
    ⟨1100,1300,5158,5340⟩,
    ⟨1100,1300,5241,5340⟩]⟩
  high := ⟨500,25,[
    ⟨8740,9482,5290,5425⟩,
    ⟨9370,9710,5374,5509⟩,
    ⟨9636,9890,5459,5595⟩,
    ⟨9832,10042,5545,5681⟩,
    ⟨9994,10194,5632,5769⟩,
    ⟨10144,10352,5719,5857⟩,
    ⟨10300,10516,5808,5947⟩,
    ⟨10464,10690,5898,6039⟩,
    ⟨10634,10870,5989,6132⟩,
    ⟨10814,11062,6082,6226⟩,
    ⟨11002,11264,6177,6323⟩,
    ⟨11202,11478,6274,6422⟩,
    ⟨11414,11708,6372,6524⟩,
    ⟨11640,11952,6474,6628⟩,
    ⟨11880,12218,6578,6737⟩,
    ⟨12140,12506,6686,6849⟩,
    ⟨12424,12822,6798,6966⟩,
    ⟨12732,13172,6914,7089⟩,
    ⟨13074,13568,7036,7219⟩,
    ⟨13460,14022,7165,7358⟩,
    ⟨13900,14560,7302,7509⟩,
    ⟨14414,15218,7450,7676⟩,
    ⟨15042,16082,7613,7867⟩,
    ⟨15850,17362,7799,8101⟩,
    ⟨17004,20116,8021,8446⟩,
    ⟨19168,30001,8327,8930⟩]⟩
  bins := [
    ⟨0,2182,6525⟩,
    ⟨2182,2489,6849⟩,
    ⟨2489,2748,7009⟩,
    ⟨2748,3267,7689⟩,
    ⟨3267,3480,8234⟩,
    ⟨3480,3585,8626⟩,
    ⟨3585,3770,8930⟩,
    ⟨3770,4498,8930⟩,
    ⟨4498,4600,9465⟩]

private theorem low_verified : panelData.low.admitted panelData.model.rawL panelData.model.goalL
    (-panelData.model.au-Chart.unitError) (-panelData.model.al) := by decide +kernel

private theorem high_verified : panelData.high.admitted panelData.model.rawH panelData.model.goalH
    (panelData.model.bl-Chart.unitError) panelData.model.bu := by decide +kernel

private theorem volumes_verified : panelData.table.general := by decide +kernel

theorem PCase020_pass : Proves true 2501 9999 500000 1000000 := by
  refine panelData.proves (by decide) (by decide) ?_
  rw [passes,Chart.Case.covers,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨by decide,⟨low_verified,high_verified⟩,volumes_verified⟩

end Furedi.Outer.Design.Panels.Map
