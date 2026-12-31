import SemidiskActualRotatedGreen
import SemidiskDifferential
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

def radialY (f:ℝ→ℝ) (p:Point):ℝ:=p.2*f (radius p)

theorem radius_smoothAt {p:Point} (hp:0<radius p):ContDiffAt ℝ ∞ radius p:=by
  unfold radius
  apply ContDiffAt.sqrt (by fun_prop)
  rcases p with ⟨x,y⟩
  change Real.sqrt (x^2+y^2)>0 at hp
  exact ne_of_gt (Real.sqrt_pos.mp hp)

theorem radialY_smooth {f:ℝ→ℝ} (hf:ContDiff ℝ ∞ f)
    (h0:∀ᶠ t in 𝓝 (0:ℝ),f t=0):ContDiff ℝ ∞ (radialY f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp:0<radius p
  · exact contDiffAt_snd.mul (hf.contDiffAt.comp p (radius_smoothAt hp))
  · have hr:radius p=0:=le_antisymm (le_of_not_gt hp) (radius_nonneg p)
    have hR:Continuous radius:=by unfold radius;fun_prop
    have ht:Tendsto radius (𝓝 p) (𝓝 (0:ℝ)):=hr ▸ hR.continuousAt
    have H:∀ᶠ q in 𝓝 p,f (radius q)=0:=ht h0
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [H] with q hq
    simp [radialY,hq]

theorem radialY_X {f:ℝ→ℝ} (hf:ContDiff ℝ ∞ f) {x y:ℝ} (hr:0<radius (x,y)) :
    HasDerivAt (fun t=>radialY f (t,y)) (y*deriv f (radius (x,y))*rPartialX x y) x := by
  simpa only [radialY,Function.comp_apply,mul_assoc] using (((hf.differentiable (by simp) _).hasDerivAt.comp x (radius_hasDerivX hr)).const_mul y)

theorem radialY_Y {f:ℝ→ℝ} (hf:ContDiff ℝ ∞ f) {x y:ℝ} (hr:0<radius (x,y)) :
    HasDerivAt (fun t=>radialY f (x,t)) (f (radius (x,y))+y*deriv f (radius (x,y))*rPartialY x y) y := by
  have H:=(hasDerivAt_id y).mul ((hf.differentiable (by simp) _).hasDerivAt.comp y (radius_hasDerivY hr))
  convert H using 1 <;> simp [radialY,mul_assoc]

#print axioms radialY_smooth
#print axioms radialY_X
#print axioms radialY_Y
end SemidiskPhysical
