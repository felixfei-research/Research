import RobinThinDomain
import RobinAgmonMass

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

theorem thin_odd_trial_orthogonal {k : ℕ} {D ε : ℝ} {ψ : ThinPoint k→ℝ}
    (hEven : ∀ᵐ z ∂domainMeasure k D ε, ψ (axialReflection k z)=ψ z) :
    (∫ z,oddCut D z.1*(ψ z)^2 ∂domainMeasure k D ε)=0 := by
  let f : ThinPoint k→ℝ := fun z => oddCut D z.1*(ψ z)^2
  have he : (fun z => f (axialReflection k z))=ᵐ[domainMeasure k D ε] fun z => -f z := by
    filter_upwards [hEven] with z hz
    change oddCut D (-(z.1))*(ψ (axialReflection k z))^2 = -(oddCut D z.1*(ψ z)^2)
    rw [hz,oddCut_odd,neg_mul]
  have hI := (axialReflection_domain k D ε).integral_comp' f
  rw [integral_congr_ae he,integral_neg] at hI
  have hh : (∫ z,f z ∂domainMeasure k D ε)=0 := by linarith
  exact hh

theorem oddCut_deriv_energy {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {x ψ : P→ℝ} (hm : Measurable x) {D : ℝ} (hD : 0<D)
    (hψ : Integrable (fun z => (ψ z)^2) μ)
    (hI : Integrable (fun z => (oddCutSlope D (x z)*ψ z)^2) μ) :
    (∫ z,(oddCutSlope D (x z)*ψ z)^2 ∂μ) ≤
      (8/D)^2*(∫ z in {z | |x z|≤D/8},(ψ z)^2 ∂μ) := by
  let S : Set P := {z | |x z|≤D/8}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hi := ((hψ.indicator hS).const_mul ((8/D)^2))
  have h := integral_mono hI hi (fun z => by
    unfold oddCutSlope
    split
    · rename_i hz
      simp only [indicator_of_mem (show z∈S from hz.le),mul_pow]
      exact le_rfl
    · simp only [zero_mul,zero_pow (by decide : (2:ℕ)≠0)]
      exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _))
  rw [integral_const_mul,integral_indicator hS] at h
  exact h

theorem oddCut_trial_mass {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {D : ℝ} (hD : 0<D) {x ψ : P→ℝ} (hm : Measurable x)
    (hψ : Integrable (fun z => (ψ z)^2) μ)
    (hnorm : (∫ z, (ψ z)^2 ∂μ)=1)
    (hmass : Integrable (fun z => (oddCut D (x z)*ψ z)^2) μ) :
    1-(∫ z in {z | |x z|≤D/8},(ψ z)^2 ∂μ) ≤ robinSquareMass μ ψ (oddCut D ∘ x) := by
  let S : Set P := {z | |x z|≤D/8}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hh := integral_mono (hψ.sub (hψ.indicator hS)) hmass (fun z => by
    change (ψ z)^2-S.indicator (fun y => (ψ y)^2) z ≤ (oddCut D (x z)*ψ z)^2
    by_cases hz : z∈S
    · rw [indicator_of_mem hz,sub_self]
      exact sq_nonneg _
    · rw [indicator_of_notMem hz,sub_zero,mul_pow,
        oddCut_sq_one_outside hD (le_of_not_ge hz),one_mul])
  change (∫ z,(ψ z)^2-S.indicator (fun y => (ψ y)^2) z ∂μ)≤_ at hh
  rw [integral_sub hψ (hψ.indicator hS),integral_indicator hS,hnorm] at hh
  exact hh

end RobinThin
