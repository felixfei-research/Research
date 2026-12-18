import CaflischRates
import CaflischCommonSpace
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace
namespace CaflischStokes
variable {ι H Ω : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω]

noncomputable def occupied (S : ι → Bool) (i : ι) : ℝ := if S i then 1 else 0

theorem local_trial_forcing (μ : Measure Ω) (f : ι → ℝ) (S : Ω → ι → Bool)
    (g : Ω → ι → H) (v : Ω → H) {polar error s : ℝ} (hS : 0 ≤ s)
    (hf : ∀ i, |f i| ≤ 1)
    (hInt : ∀ i, Integrable (fun x => occupied (S x) i) μ)
    (hmean : ∀ i, (∫ x, occupied (S x) i ∂μ) = s)
    (hF : Integrable (fun x => ⟪response f (S x) (g x),v x⟫_ℝ) μ)
    (hlocal : ∀ᵐ x ∂μ, ∀ i, S x i → |⟪g x i,v x⟫_ℝ-polar*f i| ≤ error) :
    s*(polar*(∑ i, (f i)^2)-error*(Fintype.card ι)) ≤
      ∫ x, ⟪response f (S x) (g x),v x⟫_ℝ ∂μ := by
  let G (i : ι) := polar*(f i)^2-error
  have hInt' (i : ι) : Integrable (fun x => G i*occupied (S x) i) μ := (hInt i).const_mul _
  have heq : (∫ x,∑ i,G i*occupied (S x) i ∂μ) =
      s*(polar*(∑ i,(f i)^2)-error*(Fintype.card ι)) := by
    rw [integral_finset_sum _ (fun i _ => hInt' i)]
    simp_rw [integral_const_mul,hmean,← sum_mul]
    simp [G,sum_sub_distrib,← mul_sum,nsmul_eq_mul]
    ring
  rw [← heq]
  refine integral_mono_ae (integrable_finset_sum _ (fun i _ => hInt' i)) hF ?_
  filter_upwards [hlocal] with x hx
  rw [response,sum_inner]
  apply sum_le_sum
  intro i _
  rw [real_inner_smul_left]
  by_cases ho : S x i
  · simp [occupied,ho,G]
    have hh := hx i ho
    have hP : 0 ≤ error := (abs_nonneg _).trans hh
    have hh' : |f i*(⟪g x i,v x⟫_ℝ-polar*f i)| ≤ error := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hf i) hP)
    have hn := (abs_le.mp hh').1
    nlinarith only [hn]
  · simp [occupied,ho]

theorem conic_projection_lower {d : ℕ} {k : Fin d → ℤ} (e : Fin d → ℝ)
    (hk : 0 < length k) (h : |align e k| ≤ (3/4)*length k) :
    7/16 ≤ 1-(align e k/length k)^2 := by
  have hq : |align e k/length k| ≤ 3/4 := by
    rw [abs_div,abs_of_nonneg hk.le]
    exact (div_le_iff₀ hk).2 h
  have hs := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at hs
  linarith

theorem scale_trial_energy (μ : Measure Ω) [IsProbabilityMeasure μ] (u v : Ω → H)
    {d : ℕ} {L z F B : ℝ} (hd : 2 ≤ d) (hL : 0 < L) (hz : 0 < z)
    (hF : 0 < F) (hB : 0 < B)
    (hu : Integrable (fun x => ‖u x‖^2) μ)
    (hI : Integrable (fun x => ⟪u x,v x⟫_ℝ) μ)
    (hI2 : Integrable (fun x => (⟪u x,v x⟫_ℝ)^2) μ)
    (hV : ∀ᵐ x ∂μ, ‖v x‖^2 ≤ B*L^(d-2)*z^2)
    (hForce : F*L^d ≤ ∫ x, ⟪u x,v x⟫_ℝ ∂μ) :
    (F^2/B)*L^(d+2)/z^2 ≤ ∫ x, ‖u x‖^2 ∂μ := by
  have h := trial_energy_lower μ u v (by positivity) (by positivity) hu hI hI2 hV hForce
  convert h using 1
  rw [mul_pow,← pow_mul]
  have he : L^(d*2) = L^(d+2)*L^(d-2) := by rw [← pow_add]; congr 1; omega
  rw [he]
  have hpow : L^(d-2) ≠ 0 := pow_ne_zero _ hL.ne'
  field_simp [hz.ne',hB.ne',hpow]

end CaflischStokes
