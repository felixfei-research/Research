import MakActualMarkedOneStep
open MeasureTheory Filter Finset Set
open scoped Topology
namespace MakWindow
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_original_paired_test
    (Q P : Ω→BondShape) (hQ : Measurable Q) (hP : Measurable P)
    (c : Ω→(PWVertex×PWVertex)→ℝ) (hc : ∀ z,Measurable (fun ω => c ω z))
    (m : (p : BondShape)→Ω→FiberIndex p→Bool)
    (hm : ∀ p i,Measurable (fun ω => m p ω i))
    (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
    (hΨ : ∀ U P σ,Continuous (fun z : (FiberIndex U→ℝ)×(FiberIndex P→ℝ) => Ψ U P z.1 z.2 σ)) :
    Measurable (fun ω => Ψ (Q ω) (P ω) (fun i => c ω i.val) (fun i => c ω i.val) (m (P ω) ω)) := by
  let F (q p : BondShape) ω := Ψ q p (fun i => c ω i.val) (fun i => c ω i.val) (m p ω)
  have hF (q p) : Measurable (F q p) :=
    measurable_chosen_row (fun ω σ => Ψ q p (fun i => c ω i.val) (fun i => c ω i.val) σ)
      (m p) (fun σ => by
        have Mq : Measurable (fun ω (i : FiberIndex q) => c ω i.val) := measurable_pi_lambda _ (fun i => hc i.val)
        have Mp : Measurable (fun ω (i : FiberIndex p) => c ω i.val) := measurable_pi_lambda _ (fun i => hc i.val)
        exact (hΨ q p σ).measurable.comp (Mq.prodMk Mp))
      (fun σ => (measurable_pi_lambda _ (hm p)) (measurableSet_singleton σ))
  exact measurable_shape_choice Q hQ (fun q ω => F q (P ω) ω)
    (fun q => measurable_shape_choice P hP (F q) (hF q))

theorem measurable_nested_paired_cut_test
    (Q P : Ω→BondShape) (hQ : Measurable Q) (hP : Measurable P)
    (c : Ω→(PWVertex×PWVertex)→ℝ) (hc : ∀ z,Measurable (fun ω => c ω z))
    (m : (q : BondShape)→Ω→FiberIndex q→Bool) (hm : ∀ q i,Measurable (fun ω => m q ω i))
    (r : ℕ)
    (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
    (hΨ : ∀ U P σ,Continuous (fun z : (FiberIndex U→ℝ)×(FiberIndex P→ℝ) => Ψ U P z.1 z.2 σ)) :
    Measurable (fun ω => pairedSampledTest r Ψ (Q ω) (P ω) (fun i => c ω i.val) (m (Q ω) ω)) := by
  let F (q p : BondShape) ω := pairedSampledTest r Ψ q p (fun i => c ω i.val) (m q ω)
  have hF (q p) : Measurable (F q p) :=
    measurable_chosen_row (fun ω σ => pairedSampledTest r Ψ q p (fun i => c ω i.val) σ)
      (m q) (fun σ => (paired_sampled_test_continuous r Ψ hΨ q p σ).measurable.comp
        (measurable_pi_lambda _ (fun i => hc i.val)))
      (fun σ => (measurable_pi_lambda _ (hm q)) (measurableSet_singleton σ))
  exact measurable_shape_choice Q hQ (fun q ω => F q (P ω) ω)
    (fun q => measurable_shape_choice P hP (F q) (hF q))


theorem measurable_raw_paired_cut_test
    (Q P : Ω→BondShape) (hQ : Measurable Q) (hP : Measurable P)
    (c : Ω→(PWVertex×PWVertex)→ℝ) (hc : ∀ z,Measurable (fun ω => c ω z))
    (m : (q : BondShape)→Ω→FiberIndex q→Bool) (hm : ∀ q i,Measurable (fun ω => m q ω i))
    (u : (p : BondShape)→Ω→FiberIndex p→Bool) (hu : ∀ p i,Measurable (fun ω => u p ω i))
    (r : ℕ)
    (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
    (hΨ : ∀ U P σ,Continuous (fun z : (FiberIndex U→ℝ)×(FiberIndex P→ℝ) => Ψ U P z.1 z.2 σ)) :
    Measurable (fun ω => Ψ (markedInducedShape (Q ω) (m (Q ω) ω) r) (P ω)
      (fun i => c ω i.val) (fun i => c ω i.val) (u (P ω) ω)) := by
  let F (q p : BondShape) ω := Ψ (markedInducedShape q (m q ω) r) p
    (fun i => c ω i.val) (fun i => c ω i.val) (u p ω)
  have hF (q p) : Measurable (F q p) := by
    let H (ω : Ω) (στ : (FiberIndex q→Bool)×(FiberIndex p→Bool)) :=
      Ψ (markedInducedShape q στ.1 r) p (fun i => c ω i.val) (fun i => c ω i.val) στ.2
    apply measurable_chosen_row H (fun ω => (m q ω,u p ω))
    · intro στ
      have Mq : Measurable (fun ω (i : FiberIndex (markedInducedShape q στ.1 r)) => c ω i.val) :=
        measurable_pi_lambda _ (fun i => hc i.val)
      have Mp : Measurable (fun ω (i : FiberIndex p) => c ω i.val) := measurable_pi_lambda _ (fun i => hc i.val)
      exact (hΨ _ _ _).measurable.comp (Mq.prodMk Mp)
    · intro στ
      exact ((measurable_pi_lambda _ (hm q)).prodMk (measurable_pi_lambda _ (hu p)))
        (measurableSet_singleton στ)
  exact measurable_shape_choice Q hQ (fun q ω => F q (P ω) ω)
    (fun q => measurable_shape_choice P hP (F q) (hF q))
end MakWindow
