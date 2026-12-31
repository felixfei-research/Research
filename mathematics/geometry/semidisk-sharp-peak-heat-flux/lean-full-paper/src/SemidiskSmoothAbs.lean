import SemidiskGroundExistence
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def smoothAbs (δ x : ℝ) := Real.sqrt (x^2+δ^2)-δ

theorem smoothAbs_contDiff {δ:ℝ} (hδ:0<δ) : ContDiff ℝ ∞ (smoothAbs δ) := by
  unfold smoothAbs
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.sqrt (by fun_prop)
  intro x
  positivity

theorem smoothAbs_zero {δ:ℝ} (hδ:0<δ) : smoothAbs δ 0=0 := by
  simp [smoothAbs,Real.sqrt_sq hδ.le]

theorem smoothAbs_bounds {δ:ℝ} (hδ:0<δ) (x:ℝ) :
    0≤smoothAbs δ x ∧ smoothAbs δ x≤|x| ∧ |x|-δ≤smoothAbs δ x := by
  have H:Real.sqrt (x^2+δ^2)^2=x^2+δ^2:=Real.sq_sqrt (by positivity)
  have H0:=Real.sqrt_nonneg (x^2+δ^2)
  have H1:smoothAbs δ x≥0 := by
    unfold smoothAbs
    nlinarith [sq_nonneg (Real.sqrt (x^2+δ^2)-δ)]
  have HA:|x|^2=x^2:=sq_abs x
  have H2:Real.sqrt (x^2+δ^2)≤|x|+δ := by
    apply (sq_le_sq₀ H0 (by positivity)).mp
    nlinarith [mul_nonneg (abs_nonneg x) hδ.le]
  have H3:|x|≤Real.sqrt (x^2+δ^2) := by
    apply (sq_le_sq₀ (abs_nonneg x) H0).mp
    linarith [sq_nonneg δ]
  exact ⟨H1,by unfold smoothAbs;linarith,by unfold smoothAbs;linarith⟩

theorem smoothAbs_deriv {δ:ℝ} (hδ:0<δ) (x:ℝ) :
    HasDerivAt (smoothAbs δ) (x/Real.sqrt (x^2+δ^2)) x := by
  have hp:0<x^2+δ^2:=by positivity
  have H := ((hasDerivAt_pow 2 x).add_const (δ^2)).sqrt hp.ne'
  convert H.sub_const δ using 1
  field_simp [(Real.sqrt_pos.2 hp).ne']
  ring

theorem smoothAbs_deriv_bound {δ:ℝ} (hδ:0<δ) (x:ℝ) :
    |x/Real.sqrt (x^2+δ^2)|≤1 := by
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).mpr
  rw [one_mul]
  have H:Real.sqrt (x^2+δ^2)^2=x^2+δ^2:=Real.sq_sqrt (by positivity)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,H]
  linarith [sq_nonneg δ]

theorem smoothAbs_gradient {δ:ℝ} (hδ:0<δ) {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (z:Point) :
    actualGradient (smoothAbs δ ∘ f) z=
      (f z/Real.sqrt ((f z)^2+δ^2)) • actualGradient f z := by
  have hd := ((smoothAbs_deriv hδ (f z)).comp_hasFDerivAt z (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  unfold actualGradient
  rw [hd]
  ext i
  fin_cases i <;> rfl

theorem smoothAbs_gradient_le {δ:ℝ} (hδ:0<δ) {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (z:Point) :
    ‖actualGradient (smoothAbs δ ∘ f) z‖≤‖actualGradient f z‖ := by
  rw [smoothAbs_gradient hδ hf,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (smoothAbs_deriv_bound hδ _)

theorem smoothAbs_support {δ:ℝ} (hδ:0<δ) (f:Point→ℝ) :
    Function.support (smoothAbs δ ∘ f)⊆Function.support f := by
  intro z hz
  by_contra H
  exact hz (by simp [Function.comp_def,Function.notMem_support.mp H,smoothAbs_zero hδ])

#print axioms smoothAbs_contDiff
#print axioms smoothAbs_bounds
#print axioms smoothAbs_deriv
#print axioms smoothAbs_gradient_le
#print axioms smoothAbs_support
end SemidiskPhysical
