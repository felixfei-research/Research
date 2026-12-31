import SemidiskGroundWeakPDE
import SemidiskBessel
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

def circleE (θ:ℝ):Point := (Real.cos θ,Real.sin θ)
def circleF (θ:ℝ):Point := (-Real.sin θ,Real.cos θ)
def circlePoint (x:Point) (r θ:ℝ):Point := x+r • circleE θ

def secondJet (f:Point→ℝ) (z a b:Point):ℝ := fderiv ℝ (fderiv ℝ f) z a b

theorem secondJet_partial {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (z a b:Point) :
    fderiv ℝ (fun w=>fderiv ℝ f w b) z a=secondJet f z a b := by
  have hd:ContDiff ℝ ∞ (fderiv ℝ f):=hf.fderiv_right (by simp)
  have H:=((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z
    (hd.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ b) ∘ fderiv ℝ f) z a=_
  rw [H];rfl

theorem lap_secondJet {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (z:Point) :
    planarLaplacian f z=secondJet f z (1,0) (1,0)+secondJet f z (0,1) (0,1) := by
  unfold planarLaplacian
  simp_rw [secondJet_partial hf]
  rw [Fin.sum_univ_two]
  rfl

theorem secondJet_rotated (f:Point→ℝ) (z:Point) (θ:ℝ) :
    secondJet f z (circleE θ) (circleE θ)+secondJet f z (circleF θ) (circleF θ)=
      secondJet f z (1,0) (1,0)+secondJet f z (0,1) (0,1) := by
  have hE:circleE θ=Real.cos θ • ((1,0):Point)+Real.sin θ • ((0,1):Point) := by ext <;> simp [circleE]
  have hF:circleF θ=(-Real.sin θ) • ((1,0):Point)+Real.cos θ • ((0,1):Point) := by ext <;> simp [circleF]
  rw [hE,hF]
  simp only [secondJet,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  linear_combination (((fderiv ℝ (fderiv ℝ f) z) (1,0)) (1,0)+((fderiv ℝ (fderiv ℝ f) z) (0,1)) (0,1))*(Real.sin_sq_add_cos_sq θ)

theorem circleE_deriv (θ:ℝ):HasDerivAt circleE (circleF θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
theorem circleF_deriv (θ:ℝ):HasDerivAt circleF (-circleE θ) θ := by
  exact ((Real.hasDerivAt_sin θ).neg).prodMk (Real.hasDerivAt_cos θ)

theorem circlePoint_rDeriv (x:Point) (r θ:ℝ):
    HasDerivAt (fun s=>circlePoint x s θ) (circleE θ) r := by
  have H:HasDerivAt (fun s:ℝ=>s • circleE θ) (circleE θ) r := by
    convert (hasDerivAt_id r).smul_const (circleE θ) using 1
    simp
  exact H.const_add x

theorem circlePoint_thetaDeriv (x:Point) (r θ:ℝ):
    HasDerivAt (fun t=>circlePoint x r t) (r • circleF θ) θ :=
  ((circleE_deriv θ).const_smul r).const_add x

theorem polar_rDeriv {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r θ:ℝ) :
    HasDerivAt (fun s=>f (circlePoint x s θ)) (fderiv ℝ f (circlePoint x r θ) (circleE θ)) r :=
  ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (circlePoint_rDeriv x r θ))

theorem polar_rrDeriv {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r θ:ℝ) :
    HasDerivAt (fun s=>fderiv ℝ f (circlePoint x s θ) (circleE θ))
      (secondJet f (circlePoint x r θ) (circleE θ) (circleE θ)) r := by
  have hd:ContDiff ℝ ∞ (fderiv ℝ f):=hf.fderiv_right (by simp)
  have H:HasDerivAt (fun s=>fderiv ℝ f (circlePoint x s θ))
    (fderiv ℝ (fderiv ℝ f) (circlePoint x r θ) (circleE θ)) r :=
    (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (circlePoint_rDeriv x r θ)
  simpa [secondJet] using H.clm_apply (hasDerivAt_const r (circleE θ))

theorem polar_thetaDeriv {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r θ:ℝ) :
    HasDerivAt (fun t=>f (circlePoint x r t)) (r*fderiv ℝ f (circlePoint x r θ) (circleF θ)) θ := by
  simpa using ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (circlePoint_thetaDeriv x r θ))

theorem polar_thetaGradientDeriv {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (r θ:ℝ) :
    HasDerivAt (fun t=>fderiv ℝ f (circlePoint x r t) (circleF t))
      (r*secondJet f (circlePoint x r θ) (circleF θ) (circleF θ)-fderiv ℝ f (circlePoint x r θ) (circleE θ)) θ := by
  have hd:ContDiff ℝ ∞ (fderiv ℝ f):=hf.fderiv_right (by simp)
  have H:HasDerivAt (fun t=>fderiv ℝ f (circlePoint x r t))
    (fderiv ℝ (fderiv ℝ f) (circlePoint x r θ) (r • circleF θ)) θ :=
    (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (circlePoint_thetaDeriv x r θ)
  simpa [secondJet,sub_eq_add_neg] using H.clm_apply (circleF_deriv θ)

#print axioms secondJet_partial
#print axioms secondJet_rotated
#print axioms polar_rrDeriv
#print axioms polar_thetaGradientDeriv
end SemidiskPhysical
