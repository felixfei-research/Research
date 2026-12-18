import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace HairerBath
open Complex
def bath (u v p f f₁ f₂ : ℂ) : ℂ :=
  f₂ + (u-v)*p*f₁ - u*v*p^2*f + u*f

theorem shifted_jets (u v p f f₁ f₂ k : ℂ) :
    bath u v p f (f₁+k*p*f) (f₂+2*k*p*f₁+(k+k^2*p^2)*f) =
    bath (u+k) (v-k) p f f₁ f₂ := by unfold bath; ring

theorem residual_polynomial (z w s P : ℂ) :
    bath z w (s+P) 1 (-z*s) (z^2*s^2-z) =
    -(z*(z+w)*s*P+z*w*P^2) := by unfold bath; ring

def curve (a b₀ b₁ c₀ c₁ ξ : ℝ) : ℂ :=
   -(c₀:ℂ)*((a:ℂ)+ξ*I)*((b₀:ℂ)-ξ*I)
   -(c₁:ℂ)*((a:ℂ)+ξ*I)*((b₁:ℂ)-ξ*I)

theorem curve_components (a b₀ b₁ c₀ c₁ ξ : ℝ) :
    (curve a b₀ b₁ c₀ c₁ ξ).re = -(c₀*(a*b₀+ξ^2)+c₁*(a*b₁+ξ^2)) ∧
    (curve a b₀ b₁ c₀ c₁ ξ).im = -(c₀*(b₀-a)+c₁*(b₁-a))*ξ := by
  constructor <;> simp [curve, Complex.sub_re, Complex.sub_im, Complex.add_re,
   Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im] <;> ring

theorem equilibrium_ray (T g₀ g₁ : ℝ) (hT : 0 < T) (hg : 0 < g₀+g₁) (x : ℝ) :
    (∃ ξ : ℝ, curve (1/(2*T)) (1/(2*T)) (1/(2*T)) (g₀*T) (g₁*T) ξ = (x:ℂ)) ↔
      x ≤ -(g₀+g₁)/(4*T) := by
  let a : ℝ := 1/(2*T)
  let w := (g₀+g₁)*T
  have hw : 0 < w := mul_pos hg hT
  have hbase : -(w*a^2) = -(g₀+g₁)/(4*T) := by
    dsimp [w,a]
    field_simp [ne_of_gt hT]
    <;> ring
  have hc (ξ : ℝ) :
      curve a a a (g₀*T) (g₁*T) ξ = ((-(w*a^2)-w*ξ^2 : ℝ):ℂ) := by
    apply Complex.ext
    · rw [(curve_components ..).1, Complex.ofReal_re]
      unfold w
      ring
    · rw [(curve_components ..).2, Complex.ofReal_im]
      ring
  change (∃ ξ : ℝ, curve a a a (g₀*T) (g₁*T) ξ = (x:ℂ)) ↔ _
  rw [←hbase]
  constructor
  · rintro ⟨ξ,hξ⟩
    rw [hc] at hξ
    have h := congrArg Complex.re hξ
    simp only [Complex.ofReal_re] at h
    linarith [mul_nonneg hw.le (sq_nonneg ξ)]
  · intro hx
    refine ⟨Real.sqrt ((-(w*a^2)-x)/w), ?_⟩
    rw [hc, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx) hw.le)]
    congr 1
    field_simp [ne_of_gt hw]
    <;> ring

#print axioms shifted_jets
#print axioms residual_polynomial
#print axioms curve_components
#print axioms equilibrium_ray
end HairerBath
