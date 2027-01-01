import RobinWallSmoothApprox
import RobinOddSmoothApprox
import RobinThinAxialNull
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open RobinThin
set_option maxHeartbeats 800000
structure ThinWeightApprox (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (w w' : ℝ→ℝ) where
  f : ℕ→ℝ→ℝ
  C : ℝ
  nonneg : 0≤C
  diff : ∀ n,ContDiff ℝ 1 (f n)
  bound : ∀ n x,|f n x|≤C
  derivBound : ∀ n x,|deriv (f n) x|≤C
  boundLim : ∀ x,|w x|≤C
  derivBoundLim : ∀ᵐ z ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier,|w' (z 0)|≤C
  measurable : Measurable w
  derivMeasurable : Measurable w'
  valueLimit : ∀ x,Tendsto (fun n=>f n x) atTop (𝓝 (w x))
  derivLimit : ∀ᵐ z ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier,
    Tendsto (fun n=>deriv (f n) (z 0)) atTop (𝓝 (w' (z 0)))
def thinOddApprox (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) :
    ThinWeightApprox k D ε hD hε (oddCut D) (oddCutSlope D) where
  f n:=smoothOddCut D (robinMollRadius 1 n)
  C:=max 2 (8/D)
  nonneg:=le_trans (by norm_num) (le_max_left _ _)
  diff n:=smooth_odd_diff (robin_moll_radius_pos zero_lt_one n)
  bound n x:=(smooth_odd_bound (robin_moll_radius_pos zero_lt_one n) (robin_moll_radius_le zero_lt_one n) x).trans (le_max_left _ _)
  derivBound n x:=(smooth_odd_deriv_bound hD (robin_moll_radius_pos zero_lt_one n) x).trans (le_max_right _ _)
  boundLim x:=(oddCut_abs_le D x).trans (by linarith [le_max_left 2 (8/D)])
  derivBoundLim := by
    filter_upwards with z
    unfold oddCutSlope
    split
    · rw [abs_of_pos (by positivity : 0<(8:ℝ)/D)]; exact le_max_right _ _
    · simp
  measurable:=by unfold oddCut; fun_prop
  derivMeasurable:=by
    unfold oddCutSlope
    exact measurable_const.ite (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const
  valueLimit x:=(smooth_odd_tendsto D x).comp robin_moll_radius_right
  derivLimit:=by
    filter_upwards [thin_axial_abs_level_ae_ne k D ε hD hε (D/8)] with z hz
    exact (smooth_odd_deriv_tendsto hD hz).comp robin_moll_radius_right
def thinWallApprox (k : ℕ) (D κ ε : ℝ) (hD : 0<D) (hκ : 0≤κ) (hε : 0<ε) :
    ThinWeightApprox k D ε hD hε (wall D κ ε) (wallSlope D κ ε) where
  f n:=smoothWall D κ ε (robinMollRadius 1 n)
  C:=max (smoothWallBound D κ ε) ((κ/Real.sqrt ε)*smoothWallBound D κ ε)
  nonneg:=le_trans (Real.exp_pos _).le (le_max_left _ _)
  diff n:=smooth_wall_diff (robin_moll_radius_pos zero_lt_one n)
  bound n x:=(smooth_wall_bound hD hκ (robin_moll_radius_pos zero_lt_one n) (robin_moll_radius_le zero_lt_one n) x).trans (le_max_left _ _)
  derivBound n x:=(smooth_wall_deriv_bound hD hκ (robin_moll_radius_pos zero_lt_one n) (robin_moll_radius_le zero_lt_one n) x).trans (le_max_right _ _)
  boundLim x:=by
    apply le_of_tendsto (((smooth_wall_tendsto D κ ε x).comp robin_moll_radius_right).abs)
    exact Eventually.of_forall fun n=>(smooth_wall_bound hD hκ (robin_moll_radius_pos zero_lt_one n) (robin_moll_radius_le zero_lt_one n) x).trans (le_max_left _ _)
  derivBoundLim:=by
    filter_upwards [thin_axial_level_ae_ne k D ε hD hε 0,thin_axial_abs_level_ae_ne k D ε hD hε (D/4)] with z h0 hz
    apply le_of_tendsto (((smooth_wall_deriv_tendsto (κ:=κ) (ε:=ε) h0 hz).comp robin_moll_radius_right).abs)
    exact Eventually.of_forall fun n=>(smooth_wall_deriv_bound hD hκ (robin_moll_radius_pos zero_lt_one n) (robin_moll_radius_le zero_lt_one n) (z 0)).trans (le_max_right _ _)
  measurable:=by unfold wall; fun_prop
  derivMeasurable:=by
    unfold wallSlope
    apply Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) _ measurable_const
    apply Measurable.mul _ (by unfold wall; fun_prop)
    exact (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const).mul measurable_const
  valueLimit x:=(smooth_wall_tendsto D κ ε x).comp robin_moll_radius_right
  derivLimit:=by
    filter_upwards [thin_axial_level_ae_ne k D ε hD hε 0,thin_axial_abs_level_ae_ne k D ε hD hε (D/4)] with z h0 hz
    exact (smooth_wall_deriv_tendsto h0 hz).comp robin_moll_radius_right
#print axioms thinOddApprox
#print axioms thinWallApprox
end RobinFull
