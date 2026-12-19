import QMCDoubleWellHeat
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Set Filter MeasureTheory
open scoped Topology
namespace QMC
noncomputable section

def mirrorDensity {E : Type*} (p₁ p₂ e : ℝ) (q : E → ℝ)
    (K₁ K₂ : ℝ → E → ℝ) (t : ℝ) (r : E) :=
  Real.exp (t*e)*q r/Real.sqrt 2*(p₁*K₂ t r-p₂*K₁ t r)

/-- Coulomb/Fourier positivity is a positive-definiteness property of the
pairing itself, rather than a supplied sign of the resolvent correction. -/
theorem actual_double_well_mirror_heat_sign {E : Type*} {p₁ p₂ L U a e : ℝ}
    (hp₁ : 0<p₁) (hp₂ : 0<p₂) (hL : 0<L) (hU : 0<U) (ha : 0<a)
    (q : E→ℝ) (K₁ K₂ : ℝ→E→ℝ) (ray : ℝ→E) {q' : ℝ}
    (hq₀ : q (ray 0)=0) (hqn : q'≠0) (hq : HasDerivAt (q∘ray) q' 0)
    (M : ℝ→ℝ) (hK : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<M s ∧
      L*M s ≤ K₂ (s^2) (ray s) ∧ K₁ (s^2) (ray s) ≤ U*M s*Real.exp (-a/(s^2)))
    (D : (E→ℝ)→ℝ) (hD₀ : ∀ t, 0≤D (mirrorDensity p₁ p₂ e q K₁ K₂ t))
    (hD : ∀ t>0, (∃ r, mirrorDensity p₁ p₂ e q K₁ K₂ t r ≠ 0) →
      0<D (mirrorDensity p₁ p₂ e q K₁ K₂ t))
    (hI : Integrable (fun t => D (mirrorDensity p₁ p₂ e q K₁ K₂ t)) (volume.restrict (Ioi 0))) :
    -(∫ t in Ioi 0, D (mirrorDensity p₁ p₂ e q K₁ K₂ t)) < 0 := by
  have hw := heat_profiles_imbalance hp₁ hp₂ hL hU ha hK
  have hn := normal_ray_nonzero hq₀ hqn hq
  have hN : ∀ᶠ s : ℝ in 𝓝[>] 0, mirrorDensity p₁ p₂ e q K₁ K₂ (s^2) (ray s)≠0 := by
    filter_upwards [hw,hn] with s hs hq'
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hq') (by positivity))
      (ne_of_gt hs)
  obtain ⟨d,hd,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hN
  have hpos (t : ℝ) (ht : t∈Ioo (d^2/4) (d^2)) :
      0<D (mirrorDensity p₁ p₂ e q K₁ K₂ t) := by
    have ht0 : 0<t := lt_of_le_of_lt (by positivity) ht.1
    have htS : Real.sqrt t < d := (Real.sqrt_lt' hd).2 ht.2
    have htEq : Real.sqrt t ^ 2=t := Real.sq_sqrt ht0.le
    have hg := hsmall ⟨Real.sqrt_pos.2 ht0,htS⟩
    change mirrorDensity p₁ p₂ e q K₁ K₂ ((Real.sqrt t)^2) (ray (Real.sqrt t))≠0 at hg
    rw [htEq] at hg
    exact hD t ht0 ⟨_,hg⟩
  have hd2 : (0:ℝ)<d^2 := sq_pos_of_pos hd
  have hlt : d^2/4<d^2 := by linarith only [hd2]
  have hza : (0:ℝ)<d^2/4 := by linarith only [hd2]
  exact neg_lt_zero.mpr (heat_integral_strict ⟨hza,hlt⟩
    (Filter.Eventually.of_forall hD₀) hI hpos)
end
end QMC
