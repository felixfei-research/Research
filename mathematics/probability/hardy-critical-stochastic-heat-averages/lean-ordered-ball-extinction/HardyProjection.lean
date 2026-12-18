import HardyOrderedSimple
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace HardyChaos
variable {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ : Measure Ω₁} {ν : Measure Ω₂}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def firstNoise : MeasurableSpace (Ω₁×Ω₂) :=
  MeasurableSpace.comap Prod.fst m₁

theorem firstNoise_le : (firstNoise : MeasurableSpace (Ω₁×Ω₂)) ≤ (inferInstance : MeasurableSpace (Ω₁×Ω₂)) :=
  measurable_fst.comap_le

set_option maxHeartbeats 800000 in
theorem product_fiber_condExp {f : Ω₁×Ω₂→ℝ} {g : Ω₁→ℝ}
    (hf : Integrable f (μ.prod ν)) (hg : Measurable g)
    (he : (fun x => ∫ y, f (x,y) ∂ν) =ᵐ[μ] g) :
    (fun z : Ω₁×Ω₂ => g z.1) =ᵐ[μ.prod ν] (μ.prod ν)[f|firstNoise] := by
  have hgI : Integrable g μ := hf.integral_prod_left.congr he
  have hgP : Integrable (fun z : Ω₁×Ω₂ => g z.1) (μ.prod ν) := hgI.comp_fst ν
  apply ae_eq_condExp_of_forall_setIntegral_eq firstNoise_le hf
    (fun _ _ _ => hgP.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := hs
    have hpre : Prod.fst ⁻¹' t = t ×ˢ (univ : Set Ω₂) := by ext z; simp
    rw [hpre,setIntegral_prod _ hgP.integrableOn,setIntegral_prod _ hf.integrableOn]
    simp only [Measure.restrict_univ,integral_const,measureReal_univ_eq_one,one_smul]
    exact (setIntegral_congr_ae ht (he.mono fun _ h _ => h)).symm
  · exact (hg.comp (show @Measurable (Ω₁×Ω₂) Ω₁ firstNoise m₁ Prod.fst from Measurable.of_comap_le le_rfl)).aestronglyMeasurable

noncomputable def OrderedStepTerm.sumMixed {n : ℕ} (terms : Fin n→OrderedStepTerm μ ν)
    (γ η : ℝ) (z : Ω₁×Ω₂) : ℝ := ∑ i, (terms i).mixed γ η z

noncomputable def OrderedStepTerm.sumProjected {n : ℕ} (terms : Fin n→OrderedStepTerm μ ν)
    (γ : ℝ) (x : Ω₁) : ℝ := ∑ i, (terms i).projected γ x

theorem ordered_sum_condExp {n : ℕ} (terms : Fin n→OrderedStepTerm μ ν)
    (γ η : ℝ) (hI : ∀ i,Integrable ((terms i).mixed γ η) (μ.prod ν))
    (hleft : ∀ i j,Measurable ((terms i).left j)) :
    (fun z : Ω₁×Ω₂ => OrderedStepTerm.sumProjected terms γ z.1) =ᵐ[μ.prod ν]
      (μ.prod ν)[OrderedStepTerm.sumMixed terms γ η|firstNoise] := by
  have hsum : Integrable (OrderedStepTerm.sumMixed terms γ η) (μ.prod ν) :=
    integrable_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ => hI i)
  refine product_fiber_condExp hsum ?_ ?_
  · unfold OrderedStepTerm.sumProjected OrderedStepTerm.projected orderedProjectedProduct
    fun_prop (discharger := exact hleft _ _)
  · have hh : ∀ᵐ x ∂μ, ∀ i, Integrable (fun y => (terms i).mixed γ η (x,y)) ν :=
      Filter.eventually_all.mpr (fun i => (hI i).prod_right_ae)
    filter_upwards [hh] with x hx
    unfold OrderedStepTerm.sumMixed OrderedStepTerm.sumProjected
    rw [integral_finset_sum _ (fun i _ => hx i)]
    exact Finset.sum_congr rfl (fun i _ => ordered_simple_noise_mixture_term _ _ _ _)

end HardyChaos
