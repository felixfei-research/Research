import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Set MeasureTheory
namespace VirasoroCritical

/-- The final ordered center estimate, with the angular pairing controlled by
the accumulated critical Eulerian speed. The paired logarithmic transport
estimate is developed separately. -/
theorem center_bound_of_pairing
    {T L C A : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (a p u : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 T)
    (hp : IntervalIntegrable p volume 0 T)
    (hu : IntervalIntegrable u volume 0 T)
    (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (haL : (∫ t in 0..T, |a t|) ≤ L)
    (huL : (∫ t in 0..T, u t) ≤ L)
    (hpair : ∀ t ∈ Icc 0 T, |p t| ≤ 2 * C * L * Real.exp (C * L) * u t)
    (hA : A = (∫ t in 0..T, a t) + (1/2:ℝ) * (∫ t in 0..T, p t)) :
    |A| ≤ L + C * L^2 * Real.exp (C * L) := by
  let c := 2 * C * L * Real.exp (C * L)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp' : (∫ t in 0..T, |p t|) ≤ ∫ t in 0..T, c * u t :=
    intervalIntegral.integral_mono_on hT hp.abs (hu.const_mul c) hpair
  rw [intervalIntegral.integral_const_mul] at hp'
  have hp'' : |∫ t in 0..T, p t| ≤ c * L :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans
      (hp'.trans (mul_le_mul_of_nonneg_left huL hc))
  have ha' : |∫ t in 0..T, a t| ≤ L :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans haL
  rw [hA]
  calc
    _ ≤ |∫ t in 0..T, a t| + |(1/2:ℝ) * (∫ t in 0..T, p t)| := abs_add_le _ _
    _ ≤ L + (1/2:ℝ) * (c * L) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact add_le_add ha' (mul_le_mul_of_nonneg_left hp'' (by norm_num))
    _ = _ := by dsimp [c]; ring

#print axioms center_bound_of_pairing
end VirasoroCritical

namespace VirasoroCritical
theorem integrated_transport_comparison
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {U u B b : ℝ → ℝ}
    (hU : ∀ t, HasDerivAt U (u t) t)
    (hB : ∀ t, HasDerivAt B (b t) t)
    (hU0 : U 0 = 0)
    (hUpos : ∀ t ∈ Icc 0 T, 0 ≤ U t)
    (hupos : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hdiff : ∀ t ∈ Icc 0 T, b t ≤ u t + C * u t * B t) :
    B T ≤ (B 0 + U T) * Real.exp (C * U T) := by
  let F := fun t => B t * Real.exp (-C * U t) - U t
  have hF (t : ℝ) : HasDerivAt F
      ((b t - C * u t * B t) * Real.exp (-C * U t) - u t) t := by
    have hp := ((hB t).mul (((hU t).const_mul (-C)).exp)).sub (hU t)
    convert hp using 1 <;> ring
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun t _ => (hF t).continuousAt.continuousWithinAt
    · exact fun t _ => (hF t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hF t).deriv]
      have he : Real.exp (-C * U t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hC (hUpos t ht')])
      have hh : b t - C * u t * B t ≤ u t := by linarith [hdiff t ht']
      have hm := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-C * U t))
      have hm2 := mul_le_mul_of_nonneg_left he (hupos t ht')
      linarith
  have H := hanti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)
    (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩) hT
  dsimp [F] at H
  rw [hU0, mul_zero, Real.exp_zero, mul_one, sub_zero] at H
  have H' : B T * Real.exp (-C * U T) ≤ B 0 + U T := by linarith
  rw [neg_mul, Real.exp_neg] at H'
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa [div_eq_mul_inv] using H')
#print axioms integrated_transport_comparison
end VirasoroCritical

namespace VirasoroCritical
theorem sqrt_energy_bound
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {U u E e : ℝ → ℝ}
    (hU : ∀ t, HasDerivAt U (u t) t)
    (hE : ∀ t, HasDerivAt E (e t) t)
    (hU0 : U 0 = 0) (hE0 : E 0 = 0)
    (hUpos : ∀ t ∈ Icc 0 T, 0 ≤ U t)
    (hupos : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hEpos : ∀ t, 0 ≤ E t)
    (hdiff : ∀ t ∈ Icc 0 T, e t ≤ 2 * u t * Real.sqrt (E t) + 2 * C * u t * E t) :
    Real.sqrt (E T) ≤ U T * Real.exp (C * U T) := by
  by_contra! hh
  have hx : 0 < Real.exp (C * U T) := Real.exp_pos _
  let δ := (Real.sqrt (E T) - U T * Real.exp (C * U T)) / (2 * Real.exp (C * U T))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hh) (by positivity)
  let B := fun t => Real.sqrt (E t + δ^2)
  have hB2 (t : ℝ) : B t ^ 2 = E t + δ^2 :=
    Real.sq_sqrt (by have := hEpos t; positivity)
  have hBpos (t : ℝ) : 0 < B t := Real.sqrt_pos.2 (by have := hEpos t; positivity)
  have hB (t : ℝ) : HasDerivAt B (e t / (2 * B t)) t := by
    simpa [B] using ((hE t).add_const (δ^2)).sqrt (by have := hEpos t; positivity)
  have hdom (t : ℝ) : Real.sqrt (E t) ≤ B t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hcomp := integrated_transport_comparison hT hC hU hB hU0 hUpos hupos (by
    intro t ht
    apply (div_le_iff₀ (by have := hBpos t; positivity)).2
    have H1 := mul_le_mul_of_nonneg_left (hdom t) (show 0 ≤ 2 * u t by have := hupos t ht; positivity)
    have H2 := mul_le_mul_of_nonneg_left (show E t ≤ B t ^ 2 by rw [hB2]; exact le_add_of_nonneg_right (sq_nonneg _))
      (show 0 ≤ 2 * C * u t by have := hupos t ht; positivity)
    nlinarith [hdiff t ht])
  have hB0 : B 0 = δ := by simp [B,hE0, Real.sqrt_sq_eq_abs, abs_of_pos hδ]
  rw [hB0] at hcomp
  have heq : δ * Real.exp (C * U T) =
      (Real.sqrt (E T) - U T * Real.exp (C * U T)) / 2 := by
    dsimp [δ]
    field_simp [ne_of_gt hx]
  nlinarith [hdom T]
#print axioms sqrt_energy_bound
end VirasoroCritical

namespace VirasoroCritical
/-- The endpoint bound after deriving the transport energy and pairing from
Fourier analysis. The differential inequality is explicit at this layer. -/
theorem critical_center_from_energy
    {T C L A : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {U u E e a p : ℝ → ℝ}
    (hU : ∀ t, HasDerivAt U (u t) t)
    (hE : ∀ t, HasDerivAt E (e t) t)
    (hU0 : U 0 = 0) (hE0 : E 0 = 0)
    (hUpos : ∀ t ∈ Icc 0 T, 0 ≤ U t)
    (hupos : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hEpos : ∀ t, 0 ≤ E t)
    (hdiff : ∀ t ∈ Icc 0 T, e t ≤ 2*u t*Real.sqrt (E t) + 2*C*u t*E t)
    (hpair : ∀ t ∈ Icc 0 T, |p t| ≤ 2*C*u t*Real.sqrt (E t))
    (ha : IntervalIntegrable a volume 0 T)
    (hp : IntervalIntegrable p volume 0 T)
    (hu : IntervalIntegrable u volume 0 T)
    (haL : (∫ t in 0..T, |a t|) ≤ L)
    (huL : (∫ t in 0..T, u t) ≤ L)
    (hUL : ∀ t ∈ Icc 0 T, U t ≤ L)
    (hA : A = (∫ t in 0..T, a t) + (1/2:ℝ) * (∫ t in 0..T, p t)) :
    |A| ≤ L + C * L^2 * Real.exp (C * L) := by
  apply center_bound_of_pairing hT hL hC a p u ha hp hu hupos haL huL _ hA
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hEt := sqrt_energy_bound ht.1 hC hU hE hU0 hE0
    (fun s hs => hUpos s (hsub hs)) (fun s hs => hupos s (hsub hs)) hEpos
    (fun s hs => hdiff s (hsub hs))
  have hm := mul_le_mul (hUL t ht)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hUL t ht) hC))
    (Real.exp_nonneg _) hL
  calc
    |p t| ≤ 2*C*u t*Real.sqrt (E t) := hpair t ht
    _ ≤ 2*C*u t*(L * Real.exp (C * L)) :=
      mul_le_mul_of_nonneg_left (hEt.trans hm) (by have := hupos t ht; positivity)
    _ = 2*C*L*Real.exp (C*L)*u t := by ring
#print axioms critical_center_from_energy
end VirasoroCritical
