import SteklovBoundaryPositiveArc
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace SharpSteklov
set_option maxHeartbeats 2000000
def steklovProbePoint (K : DiameterAlignedBody) (c : Plane) {n : ℕ} (i : Fin n) :=
  steklovRadialChart K c 0 ((i.val+1:ℝ)/(n+1))
theorem steklov_probe_param_inside {n : ℕ} (i : Fin n) : (i.val+1:ℝ)/(n+1)∈Ioo (-1:ℝ) 1 := by
  have h : (i.val:ℝ)<n := by exact_mod_cast i.isLt
  constructor
  · have hpos : 0<(i.val+1:ℝ)/(n+1):=by positivity
    linarith
  · exact (div_lt_one (by positivity)).mpr (by linarith)
theorem steklov_probePoint_injective (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier) (n : ℕ) :
    Function.Injective (steklovProbePoint K c (n:=n)) := by
  intro i j h
  have H:=congrArg (steklovSquareChartInv c 0) h
  simp only [steklovProbePoint,steklov_square_chart_inv K hc] at H
  have H':(i.val:ℝ)=j.val := by
    have hpos : (n+1:ℝ)≠0:=by positivity
    field_simp [hpos] at H
    linarith
  exact Fin.ext (by exact_mod_cast H')
def steklovProbePoly {n : ℕ} (p : Fin n→Plane) (i : Fin n) (z : Plane) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, ⟪z-p j,z-p j⟫_ℝ / ⟪p i-p j,p i-p j⟫_ℝ
theorem steklov_probe_poly_smooth {n : ℕ} (p : Fin n→Plane) (i : Fin n) :
    ContDiff ℝ 1 (steklovProbePoly p i) := by
  unfold steklovProbePoly
  have H (j : Fin n) : ContDiff ℝ 1 (fun z=>⟪z-p j,z-p j⟫_ℝ/⟪p i-p j,p i-p j⟫_ℝ) := by
    apply ContDiff.div_const
    simp_rw [real_inner_self_eq_norm_sq]
    exact ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ))
  generalize Finset.univ.erase i = S
  induction S using Finset.induction_on with
  | empty=>simp;exact contDiff_const
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact (H j).mul ih
theorem steklov_probe_poly_eval {n : ℕ} (p : Fin n→Plane) (hp : Function.Injective p) (i j : Fin n) :
    steklovProbePoly p i (p j)=if i=j then 1 else 0 := by
  classical
  unfold steklovProbePoly
  by_cases h:i=j
  · subst j
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro k hk
    apply div_self
    intro h0
    apply (Finset.mem_erase.mp hk).1
    exact (hp (sub_eq_zero.mp (inner_self_eq_zero.mp h0))).symm
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩)
    simp
#print axioms steklov_probePoint_injective
#print axioms steklov_probe_poly_smooth
#print axioms steklov_probe_poly_eval
end SharpSteklov
