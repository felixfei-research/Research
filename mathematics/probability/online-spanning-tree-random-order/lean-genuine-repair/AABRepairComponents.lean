import AABRepairContraction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

open SimpleGraph Set MeasureTheory ProbabilityTheory

namespace AABRepair

theorem component_ofLE_surj {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) :
    Function.Surjective (ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)) := by
  intro c
  induction c using ConnectedComponent.ind with
  | _ v => exact ⟨G.connectedComponentMk v,rfl⟩

theorem quotient_label_factor {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    {R r : ℕ} (base : G.ConnectedComponent ≃ Fin (R+1)) (out : H.ConnectedComponent ≃ Fin (r+1)) :
    ∃ g : Fin (R+1) → Fin (r+1),
      Function.Surjective g ∧ ∀ u : V,
      g (base (G.connectedComponentMk u)) = out (H.connectedComponentMk u) := by
  let f := ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  refine ⟨out ∘ f ∘ base.symm, out.surjective.comp ((component_ofLE_surj hle).comp base.symm.surjective),?_⟩
  intro v
  simp [Function.comp_def,f]

theorem actual_graph_stage_contraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {δ q : ℝ} (hn : 0<n) (hδ : 0<δ) (hq : 0<q) (hq1 : q<1/8)
    (A U : SimpleGraph (Fin n)) (good : goodStart δ U) (R : ℕ)
    (base : A.ConnectedComponent ≃ Fin (R+1))
    (Later : Ω → SimpleGraph (Fin n)) (L : Ω → List (Offer (Fin n)))
    (r : Ω → ℕ) (hr : Measurable r)
    (out : ∀ ω, (runStage (Later ω) A (L ω)).ConnectedComponent ≃ Fin (r ω+1))
    (marks : (Fin n × Fin n) → Set Ω)
    (p : ℝ) (hp : p=choosePrice q/(2*n*δ)) (hp1 : p≤1)
    (hmarks : ∀ e, MeasurableSet (marks e)) (hprob : ∀ e, U.Adj e.1 e.2 → μ.real (marks e)=p)
    (indepCuts : ∀ f : Fin (R+1) → Bool,
      iIndepSet (fun e : ↥(unseenCut U (f ∘ base ∘ A.connectedComponentMk)) =>
        (marks e.val)ᶜ) μ)
    (markOfOffer : ∀ ω e, ω ∈ marks e →
      ∃ o ∈ L ω, o.cheap = true ∧ ((o.x=e.1 ∧ o.y=e.2) ∨ (o.x=e.2 ∧ o.y=e.1))) :
    (∫ ω, (r ω:ℝ) ∂μ) ≤ 2*q*R := by
  classical
  have hf (ω) := quotient_label_factor (stage_mono (Later ω) A (L ω)) base (out ω)
  let g (ω) := Classical.choose (hf ω)
  have hg (ω) := (Classical.choose_spec (hf ω)).1
  have hf' (ω) := (Classical.choose_spec (hf ω)).2
  apply conditional_stage_components μ hn hδ hq hq1 U good (base ∘ A.connectedComponentMk)
    marks p hp hp1 hmarks hprob indepCuts r hr g
  · intro ω
    exact (hg ω).comp (base.surjective.comp Quot.mk_surjective)
  · intro ω e he
    change g ω (base (A.connectedComponentMk e.1)) =
      g ω (base (A.connectedComponentMk e.2))
    change Classical.choose (hf ω) _ = Classical.choose (hf ω) _
    rw [hf' ω, hf' ω]
    obtain ⟨o,ho,hc,horient⟩ := markOfOffer ω e he
    have hp := stage_contains_each_cheap (Later ω) A (L ω) ho hc
    rcases horient with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [← hx,← hy]
      exact congrArg (out ω) (ConnectedComponent.sound hp)
    · rw [← hy,← hx]
      exact congrArg (out ω) (ConnectedComponent.sound hp.symm)

end AABRepair
