import MakActualLabelTest
import MakShapeMixture
open MeasureTheory Filter Set
open scoped Topology
namespace MakWindow
variable {Ω J : Type*} [MeasurableSpace Ω] [Encodable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem labelled_shape_observation
    (shape : ℕ→Ω→J) (shape₀ : Ω→J)
    (hs : ∀ n,Measurable (shape n)) (hs₀ : Measurable shape₀)
    (he : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,shape n ω=shape₀ ω)
    (T : J→ℕ→Ω→ℝ) (T₀ : J→Ω→ℝ)
    (hT : ∀ q n,Measurable (T q n)) (hT₀ : ∀ q,Measurable (T₀ q))
    (C : ℝ) (hC : 0≤C)
    (hB : ∀ q n ω,|T q n ω|≤C) (hB₀ : ∀ q ω,|T₀ q ω|≤C)
    (hF : ∀ q,Tendsto (fun n => ∫ ω,({ω | shape n ω=q} : Set Ω).indicator (T q n) ω ∂μ)
       atTop (𝓝 (∫ ω,({ω | shape₀ ω=q} : Set Ω).indicator (T₀ q) ω ∂μ))) :
    Tendsto (fun n => ∫ ω,T (shape n ω) n ω ∂μ)
      atTop (𝓝 (∫ ω,T₀ (shape₀ ω) ω ∂μ)) := by
  classical
  let Z n := fun ω => T (shape n ω) n ω
  let Z₀ := fun ω => T₀ (shape₀ ω) ω
  have hm (s : Ω→J) (t : J→Ω→ℝ) (hs' : Measurable s) (ht : ∀ q,Measurable (t q)) :
      Measurable (fun ω => t (s ω) ω) := by
    intro A hA
    have hEq : (fun ω => t (s ω) ω) ⁻¹' A = ⋃ q : J,({ω | s ω=q} ∩ (t q) ⁻¹' A) := by
      ext ω
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
      exact ⟨fun h => ⟨s ω,rfl,h⟩,fun ⟨q,h,hq⟩ => h ▸ hq⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun q => (hs' (measurableSet_singleton q)).inter (ht q hA)
  have hi (z : Ω→ℝ) (hz : Measurable z) (hb : ∀ ω,|z ω|≤C) : Integrable z μ :=
    (integrable_const C).mono' hz.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hb ω)
  apply exact_shape_mixture μ shape shape₀ hs hs₀ he Z Z₀ C hC
  · exact fun n => Eventually.of_forall fun ω => hB (shape n ω) n ω
  · exact Eventually.of_forall fun ω => hB₀ (shape₀ ω) ω
  · exact fun n => hi _ (hm _ _ (hs n) (fun q => hT q n)) (fun ω => hB _ _ _)
  · exact hi _ (hm _ _ hs₀ hT₀) (fun ω => hB₀ _ _)
  · intro q
    have hn (n) : ({ω | shape n ω=q} : Set Ω).indicator (Z n) =
        ({ω | shape n ω=q} : Set Ω).indicator (T q n) := by
      funext ω
      by_cases h : shape n ω=q <;> simp [Z,Set.indicator,h]
    have h₀ : ({ω | shape₀ ω=q} : Set Ω).indicator Z₀ =
        ({ω | shape₀ ω=q} : Set Ω).indicator (T₀ q) := by
      funext ω
      by_cases h : shape₀ ω=q <;> simp [Z₀,Set.indicator,h]
    simpa only [hn,h₀] using (hF q)
end MakWindow
