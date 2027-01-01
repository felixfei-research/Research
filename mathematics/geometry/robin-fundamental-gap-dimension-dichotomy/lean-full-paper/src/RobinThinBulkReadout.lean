import RobinThinReadoutIntegrable
import RobinSmoothFormConvergence
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 900000
theorem thin_expansion_zero (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    (thinProjectedExpansion k D ε hD hε 0).carrier=(thinPhysicalRegion k D ε hD hε).carrier := by
  change expandedWallSet _ _ _ 0=thinPhysicalSet k D ε
  rw [thin_physical_wall_eq k hD hε]
  simp [expandedWallSet]
theorem thin_bulk_fubini (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {F : Point (k+3)→ℝ} (hF : Continuous F) :
    Integrable (thinProjectedSliceReadout k D ε 0 F) ∧
    (∫ z in (thinPhysicalRegion k D ε hD hε).carrier,F z)=∫ x,thinProjectedSliceReadout k D ε 0 F x := by
  have H:=thin_expansion_fubini k hD hε 0 hF
  rwa [thin_expansion_zero k hD hε] at H
theorem smooth_H1_mass_norm_sq {d : ℕ} [Nontrivial (Point d)] (K : Region d) {f : Point d→ℝ} (hf : ContDiff ℝ 1 f) :
    ‖H1Mass K (H1SmoothValue K f hf)‖^2=∫ z in K.carrier,f z^2 := by
  rw [EndoConnected.endo_Lp_norm_sq]
  exact integral_congr_ae ((H1_smooth_mass_ae K f hf).mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz)
theorem smooth_H1_partial_norm_sq {d : ℕ} [Nontrivial (Point d)] (K : Region d) {f : Point d→ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    ‖partialMap K.carrier i (H1SmoothValue K f hf).val‖^2=∫ z in K.carrier,(bulkPartial i f z)^2 := by
  rw [EndoConnected.endo_Lp_norm_sq]
  exact integral_congr_ae ((H1_smooth_partial_ae K f hf i).mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz)
def thinPressurePotential (k : ℕ) (D ε β C x : ℝ) : ℝ :=
  (β/ε)*RobinGap.ratio (k+2) (min (1/10) (shape D x))-C*β^2
theorem thin_pressure_potential_continuous (k : ℕ) {D : ℝ} (hD : 0<D) (ε β C : ℝ) :
    Continuous (thinPressurePotential k D ε β C) := by
  unfold thinPressurePotential RobinGap.ratio
  have hs : Continuous (shape D) := by unfold shape; fun_prop
  let a:=fun x=>min (1/10) (shape D x)
  have ha : Continuous a:=continuous_const.min hs
  have ha0 (x : ℝ) : 0≤a x := le_min (by norm_num) (by unfold shape; positivity)
  have ha1 (x : ℝ) : a x≤1/10:=min_le_left _ _
  have hden (x : ℝ) : 4-2*a x^2≠0 := by have H:=ha0 x; have H':=ha1 x; nlinarith
  exact continuous_const.mul (((continuous_const.sub (continuous_const.mul ha)).div
    (continuous_const.sub (continuous_const.mul (ha.pow 2))) hden).add continuous_const) |>.sub continuous_const
theorem thin_pressure_potential_inside (k : ℕ) {D ε β C x : ℝ} (hD : 0<D) (hx : |x|<D/2) :
    thinPressurePotential k D ε β C x=(β/ε)*RobinGap.ratio (k+2) (shape D x)-C*β^2 := by
  unfold thinPressurePotential
  rw [min_eq_right (shape_bounds hD hx.le).2]
theorem axial_join_first (d : ℕ) (x : ℝ) (y : Point (d+1)) : axialJoin d x y 0=x := by
  simp [axialJoin,PiLp.add_apply,tail_embed_zero,EuclideanSpace.single_apply]
theorem thin_weighted_bulk_readout (k : ℕ) (D ε : ℝ) (P : ℝ→ℝ) (F : Point (k+3)→ℝ) (x : ℝ) :
    thinProjectedSliceReadout k D ε 0 (fun z=>P (z 0)*F z) x=P x*thinProjectedSliceReadout k D ε 0 F x := by
  by_cases hx : x∈thinAxialInterval D
  · simp only [thinProjectedSliceReadout,indicator_of_mem hx,axial_join_first,integral_const_mul]
  · simp [thinProjectedSliceReadout,indicator_of_notMem hx]
#print axioms thin_expansion_zero
#print axioms thin_bulk_fubini
#print axioms smooth_H1_mass_norm_sq
#print axioms smooth_H1_partial_norm_sq
#print axioms thin_pressure_potential_continuous
#print axioms thin_pressure_potential_inside
#print axioms thin_weighted_bulk_readout
end RobinFull
