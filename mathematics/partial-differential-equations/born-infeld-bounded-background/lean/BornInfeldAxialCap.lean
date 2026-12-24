import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

noncomputable section
namespace BornInfeldAtomicCaps

/-- Exact quadratic and quartic terms of the axial chart, with the two derivatives
of the smooth remainder represented by bz and bs. -/
theorem axial_gap_exact (r a az b bs bz : ℝ) :
    let B := 2*b + r^2*bs
    let κ := -2*az - 4*a^2
    1 - (1 + r^2*az + r^4*bz)^2 - (2*r*(a+r^2*B))^2 =
      r^2*(κ+r^2*(-2*bz-az^2-2*r^2*az*bz-r^4*bz^2-8*a*B-4*r^2*B^2)) := by
  dsimp
  ring

/-- With actual oscillator y''=-β y^(d-1), a=y'/(2y) gives the exact
quadratic gap coefficient, irrespective of the choice of axial remainder. -/
theorem oscillator_kappa_exact (y v acc a az β : ℝ) (n : ℕ)
    (hy : y ≠ 0) (ha : a = v/(2*y))
    (haz : az = (acc*y-v^2)/(2*y^2))
    (hacc : acc = -β*y^(n+1)) :
    -2*az-4*a^2 = β*y^n := by
  rw [ha,haz,hacc,pow_succ]
  field_simp
  ring

/-- Actual derivative relation for κ=β y^(d-2), n=d-2. -/
theorem oscillator_kappa_log_derivative {y : ℝ → ℝ} {z β v a : ℝ}
    (n : ℕ) (hy : y z ≠ 0) (hdy : HasDerivAt y v z)
    (ha : a = v/(2*y z)) :
    HasDerivAt (fun x => β * y x^(n+1))
      (2*(↑(n+1) : ℝ)*a*(β*y z^(n+1))) z := by
  convert (hdy.pow (n+1)).const_mul β using 1
  rw [ha,pow_succ]
  simp only [Nat.add_sub_cancel]
  field_simp

/-- The coefficient of the singular 1/r axial divergence vanishes,
using the derivative of the real inverse square-root. Here n=d-2=2(m-2). -/
theorem axial_inverse_sqrt_cancellation {κ : ℝ → ℝ} {z κz a : ℝ} (n : ℕ)
    (hk : 0 < κ z) (hD : HasDerivAt κ κz z)
    (hlog : κz = 2*(n:ℝ)*a*κ z) :
    HasDerivAt (fun x => κ x ^ (-(1/2):ℝ))
      (-(n:ℝ)*a*κ z ^ (-(1/2):ℝ)) z := by
  convert hD.rpow_const (p := -(1/2:ℝ)) (Or.inl hk.ne') using 1
  rw [hlog]
  have hr : κ z * κ z ^ (-(1/2:ℝ)-1) = κ z ^ (-(1/2):ℝ) := by
    nth_rw 1 [← Real.rpow_one (κ z)]
    rw [← Real.rpow_add hk]
    congr 1
    ring
  calc
    _ = -(n:ℝ)*a*(κ z * κ z ^ (-(1/2:ℝ)-1)) := by rw [hr]
    _ = _ := by ring

/-- The conical endpoint gap (Eq. (cap-gap)), with w=R^d. The actual
angular variable g=1-cosθ satisfies sin²θ=g(2-g). -/
def capL (w g A K : ℝ) := 2*A-w*(g*A^2+(2-g)*K^2)

theorem cap_gap_exact (w g A K sine : ℝ) (hsine : sine^2 = g*(2-g)) :
    1-(-1+w*g*A)^2-(w*K*sine)^2 = w*g*capL w g A K := by
  unfold capL
  calc
    _ = 1-(-1+w*g*A)^2-w^2*K^2*sine^2 := by ring
    _ = _ := by rw [hsine]; ring

/-- Uniform strict cap positivity for the scale w chosen small in the
analytic endpoint construction; the angular variable ranges over the whole sphere. -/
theorem cap_uniform_positive (w g A K amin C : ℝ)
    (hw : 0 ≤ w) (hg0 : 0 ≤ g) (hg2 : g ≤ 2) (ha : amin ≤ A)
    (hA : A^2 ≤ C) (hK : K^2 ≤ C)
    (hthin : 2*w*C < amin) :
    amin < capL w g A K := by
  have hsum : g*A^2+(2-g)*K^2 ≤ 2*C := by
    nlinarith [mul_le_mul_of_nonneg_left hA hg0,
      mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hg2)]
  have ht := mul_le_mul_of_nonneg_left hsum hw
  unfold capL
  nlinarith

/-- Match the cap's quadratic axial jet with a=(y'/2y), as in Eq. (cap). -/
theorem cap_exact_quadratic_match (R a K : ℝ) (n : ℕ)
    (hR : R ≠ 0) (hK : K=(2*a+1/R)/R^(n+1)) :
    -1/(2*R)+R^(n+1)*K/2=a := by
  rw [hK]
  field_simp
  ring

/-- At fixed R, the bounded endpoint remainder has zero axis value when
the exact log derivative is imposed. Here n=d-2; the identity is obtained
from κ=R^n L(R,0)/2 and the matched axial oscillator. -/
theorem cap_axis_logDerivative (R L Lr a K : ℝ) (n : ℕ)
    (hR : 0 < R) (hL : 0 < L)
    (hK : 2*a+1/R=R^(n+1)*K)
    (hκ : (n:ℝ)/R+Lr/L = -2*(n:ℝ)*a) :
    Lr = -(n:ℝ)*R^(n+1)*K*L := by
  have h1 : Lr/L = -(n:ℝ)*(R^(n+1)*K) := by
    calc
      Lr/L = -(n:ℝ)*(2*a+1/R) := by linarith [show (n:ℝ)/R=(n:ℝ)*(1/R) by ring]
      _ = _ := by rw [hK]
  calc
    Lr = (-(n:ℝ)*(R^(n+1)*K))*L := (div_eq_iff hL.ne').mp h1
    _ = _ := by ring

/-- Endpoint angular divergence factor Lambda(R,0) vanishes. This is
the leading cancellation at the tip, not an arbitrary regularity premise. -/
theorem cap_axis_divergence_cancel (R L Lr K : ℝ) (m : ℕ)
    (hR : 0 < R) (hL : 0 < L)
    (hLr : Lr = -2*(↑(m-2):ℝ)*R^((m-2)+(m-1))*K*L) :
    Lr/(2*R^(m-1)*(Real.sqrt L)^3) +
      R^(m-2)*K*(↑(m-2):ℝ)/Real.sqrt L = 0 := by
  rw [hLr,pow_add]
  have hs : (Real.sqrt L)^2=L := Real.sq_sqrt hL.le
  field_simp [hR.ne', Real.sqrt_ne_zero'.mpr hL]
  rw [hs]
  ring

/-- The actual g^{-1/2} factor is rendered bounded by exact axial cancellation
plus the angular derivative bound on [0,2], giving Eq. (bounded-cap). -/
theorem cap_bounded_divergence {Λ Λg : ℝ → ℝ} (g C R : ℝ) (m : ℕ)
    (hR : 0 < R) (hC : 0 ≤ C) (hg : g ∈ Set.Icc (0:ℝ) 2) (hg0 : 0 < g)
    (h0 : Λ 0 = 0)
    (hD : ∀ x ∈ Set.Icc (0:ℝ) 2, HasDerivWithinAt Λ (Λg x) (Set.Icc 0 2) x)
    (hbound : ∀ x ∈ Set.Icc (0:ℝ) 2, |Λg x| ≤ C*R^(m-2)) :
    |Λ g/Real.sqrt g| ≤ C*R^(m-2)*Real.sqrt g := by
  have h := (convex_Icc (0:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD (by simpa only [Real.norm_eq_abs] using hbound) (by norm_num : (0:ℝ) ∈ Set.Icc 0 2) hg
  rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hg0] at h
  rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hg0)]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hg0)).mpr
  calc
    |Λ g| ≤ C*R^(m-2)*g := h
    _ = C*R^(m-2)*Real.sqrt g * Real.sqrt g := by
      calc
        _ = C*R^(m-2)*(Real.sqrt g)^2 := by rw [Real.sq_sqrt hg0.le]
        _ = _ := by ring

#print axioms axial_gap_exact
#print axioms oscillator_kappa_exact
#print axioms oscillator_kappa_log_derivative
#print axioms axial_inverse_sqrt_cancellation
#print axioms cap_gap_exact
#print axioms cap_uniform_positive
#print axioms cap_exact_quadratic_match
#print axioms cap_axis_logDerivative
#print axioms cap_axis_divergence_cancel
#print axioms cap_bounded_divergence
end BornInfeldAtomicCaps

