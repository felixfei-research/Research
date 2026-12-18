import AABRepairConnected

open scoped BigOperators
open Set Filter MeasureTheory ProbabilityTheory SimpleGraph
namespace AABRepair

/-- A frozen starting history, with an actual list of genuine marked offers
under its conditional law. The exact two-uniform-coordinate eligibility
probability and independence on distinct unordered edges are primitive
inputs from the original conditional arrival model. -/
structure FrozenStage (n : ℕ) (δ q : ℝ) (A U : SimpleGraph (Fin n)) (Ω : Type*)
    [MeasurableSpace Ω] where
  law : Measure Ω
  isProbability : IsProbabilityMeasure law
  later : Ω → SimpleGraph (Fin n)
  offers : Ω → List (Offer (Fin n))
  r : Ω → ℕ
  r_meas : Measurable r
  labels : ∀ ω, (runStage (later ω) A (offers ω)).ConnectedComponent ≃ Fin (r ω+1)
  marks : (Fin n × Fin n) → Set Ω
  marks_meas : ∀ e, MeasurableSet (marks e)
  probability : ∀ e, U.Adj e.1 e.2 → law.real (marks e) = choosePrice q/(2*n*δ)
  indep : ∀ b : Fin n → Bool,
    iIndepSet (fun e : ↥(unseenCut U b) => (marks e.val)ᶜ) law
  markedOffer : ∀ ω e, ω ∈ marks e → ∃ o ∈ offers ω,
    o.cheap = true ∧ ((o.x=e.1 ∧ o.y=e.2) ∨ (o.x=e.2 ∧ o.y=e.1))

noncomputable def residual {n : ℕ} (A : SimpleGraph (Fin n)) : ℝ := (components A:ℝ)-1

theorem enum_residual {n : ℕ} (A : SimpleGraph (Fin n)) {r : ℕ}
    (e : A.ConnectedComponent ≃ Fin (r+1)) : residual A=r := by
  have h := Nat.card_congr e
  simp only [Nat.card_fin] at h
  unfold residual components
  rw [h]
  push_cast
  ring

theorem residual_nonneg {n : ℕ} [Nonempty (Fin n)] (A : SimpleGraph (Fin n)) :
    0≤residual A := by
  have h : (1:ℝ)≤components A := by exact_mod_cast components_positive A
  exact sub_nonneg.mpr h

theorem residual_size {n : ℕ} (A : SimpleGraph (Fin n)) : residual A≤n := by
  have h : components A≤n := by
    have hh := Nat.card_le_card_of_surjective (A.connectedComponentMk) Quot.mk_surjective
    simpa [components] using hh
  have h' : (components A:ℝ)≤n := by exact_mod_cast h
  unfold residual
  linarith

theorem expected_frozen_residual {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {δ q : ℝ} (hn : 0<n) (hδ : 0<δ) (hq : 0<q) (hq1 : q<1/8)
    (hp : choosePrice q/(2*n*δ)≤1)
    {A U : SimpleGraph (Fin n)} (x : FrozenStage n δ q A U Ω) (good : goodStart δ U) :
    (∫ ω, (x.r ω:ℝ) ∂x.law) ≤ 2*q*residual A := by
  classical
  letI : IsProbabilityMeasure x.law := x.isProbability
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let k := components A-1
  have hk : k+1=components A := by have := components_positive A; omega
  letI := Fintype.ofFinite A.ConnectedComponent
  let base : A.ConnectedComponent ≃ Fin (k+1) :=
    Fintype.equivFinOfCardEq (by rw [hk,components,Nat.card_eq_fintype_card])
  rw [enum_residual A base]
  apply actual_graph_stage_contraction x.law hn hδ hq hq1 A U good k base x.later x.offers
    x.r x.r_meas x.labels x.marks _ rfl hp x.marks_meas x.probability
  · intro f
    exact x.indep (f ∘ base ∘ A.connectedComponentMk)
  · exact x.markedOffer

theorem frozen_residual_le_volume {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {δ q : ℝ} {A U : SimpleGraph (Fin n)} (x : FrozenStage n δ q A U Ω) :
    (∫ ω, (x.r ω:ℝ) ∂x.law) ≤ n := by
  letI : IsProbabilityMeasure x.law := x.isProbability
  have h (ω) : (x.r ω:ℝ)≤n := by
    rw [← enum_residual _ (x.labels ω)]
    exact residual_size _
  calc
    _ ≤ ∫ _ : Ω, (n:ℝ) ∂x.law := integral_mono_of_nonneg
      (ae_of_all _ (fun _ => by positivity)) (integrable_const _) (ae_of_all _ h)
    _ = _ := by simp

end AABRepair
