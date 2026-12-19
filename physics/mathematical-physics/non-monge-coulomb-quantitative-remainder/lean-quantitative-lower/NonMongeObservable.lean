import NonMongeMain
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonMongeCoulomb
variable {S : Type*} [MeasurableSpace S]

def branchZ (μ : Measure S) (g₁ g₂ : S → ℝ) : ℝ :=
  ((∫ x, g₁ x ∂μ)+(∫ x, g₂ x ∂μ))/2

theorem exact_branch_observable (C : Charts S) (μ : Measure S) (γ : Measure Config)
    (hf : feasible (target C μ) γ) (f : X→ℝ) (hm : Measurable f)
    (hi : Integrable f (target C μ)) (g₁ g₂ : S→ℝ)
    (h0 : ∀ x, f (C.site 0 x)=0) (h1 : ∀ x, f (C.site 1 x)=g₁ x)
    (h2 : ∀ x, f (C.site 2 x)=0) (h3 : ∀ x, f (C.site 3 x)=g₂ x)
    (h4 : ∀ x, f (C.site 4 x)=0) :
    Integrable (dual f) γ ∧ (∫ q, dual f q ∂γ)=branchZ μ g₁ g₂ := by
  obtain ⟨hdi,hde⟩ := dual_integral (target C μ) γ hf hm hi
  refine ⟨hdi,?_⟩
  have integSite : ∀ i, Integrable f (siteMeasure C μ i) := by
    intro i
    fin_cases i <;>
      simp only [target, integrable_smul_measure (by norm_num : (1/12:ℝ≥0∞) ≠ 0) (by norm_num : (1/12:ℝ≥0∞) ≠ ∞),
        integrable_add_measure] at hi <;>
      tauto
  have localIntegral (i : Fin 5) : (∫ x, f x ∂siteMeasure C μ i) = ∫ x, f (C.site i x) ∂μ :=
    integral_map (C.embed i).measurable.aemeasurable hm.aestronglyMeasurable
  rw [hde]
  unfold target
  rw [integral_smul_measure]
  simp only [integral_add_measure, integrable_add_measure, integSite, and_self, localIntegral, h0,h1,h2,h3,h4,
    integral_zero, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, branchZ]
  ring

theorem branch_contact_eval (C : Charts S) (f : X→ℝ) (g₁ g₂ : S→ℝ)
    (h0 : ∀ x, f (C.site 0 x)=0) (h1 : ∀ x, f (C.site 1 x)=g₁ x)
    (h2 : ∀ x, f (C.site 2 x)=0) (h3 : ∀ x, f (C.site 3 x)=g₂ x)
    (h4 : ∀ x, f (C.site 4 x)=0) :
    ∀ p∈patterns, ∀ x, dual f (pick p.1 p.2.1 p.2.2 C x) =
      if p.1=3 ∨ p.2.1=3 ∨ p.2.2=3 then g₂ x else g₁ x := by
  intro p hp x
  simp only [patterns, Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;>
    subst p <;> norm_num [dual,pick,f₁,f₂,f₃,h0,h1,h2,h3,h4,Fin.ext_iff]

end NonMongeCoulomb
