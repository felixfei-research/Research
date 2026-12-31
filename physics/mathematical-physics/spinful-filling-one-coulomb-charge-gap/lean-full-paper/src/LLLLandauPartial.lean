import LLLLandauJet
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
namespace LLLCharge
noncomputable section
open Complex

def landauDx (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := fderiv ℝ f p (1,0)
def landauDy (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := fderiv ℝ f p (0,1)

theorem landau_partial_x {f : ℝ × ℝ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun t : ℝ => f (t,y)) (landauDx f (x,y)) x := by
  have H : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hf.hasFDerivAt.comp_hasDerivAt x H

theorem landau_partial_y {f : ℝ × ℝ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun t : ℝ => f (x,t)) (landauDy f (x,y)) y := by
  have H : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hf.hasFDerivAt.comp_hasDerivAt y H

theorem landau_partial_x_contDiff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (landauDx f) := by
  unfold landauDx
  exact (hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

theorem landau_partial_y_contDiff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (landauDy f) := by
  unfold landauDy
  exact (hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

theorem landau_mixed_partial {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    landauDx (landauDy f) p = landauDy (landauDx f) p := by
  have hF := (hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable (by norm_num)
  unfold landauDx landauDy
  rw [fderiv_clm_apply (hF p) (differentiableAt_const _), fderiv_clm_apply (hF p) (differentiableAt_const _)]
  simpa using ((hf.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)) (1,0) (0,1)

#print axioms landau_partial_x
#print axioms landau_partial_y
#print axioms landau_mixed_partial
end
end LLLCharge
