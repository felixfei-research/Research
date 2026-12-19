import MakActualDegreeRows
open Finset
namespace MakWindow

def chartCutPair {V : Type*} [DecidableEq V] (A : CostPatch V) (R : ℝ) (D : ℕ)
    (u v : V) : Prop :=
  v∈chartNeighbours A u R ∧ (chartNeighbours A u R).card≤D ∧ (chartNeighbours A v R).card≤D

theorem chart_cut_pair_match {U V : Type*} [DecidableEq U] [DecidableEq V]
    (A : CostPatch U) (B : CostPatch V) (e : U ↪ V) (δ R : ℝ) (D : ℕ)
    (hδ : 0≤δ) (h : A.matches B e δ)
    (a z : U) (ha : a∈A.vertices) (hz : z∈A.vertices)
    (hg₁ : ∀ y∈B.vertices, B.adjacent (e a) y → δ < |B.cost (e a) y-R|)
    (hg₂ : ∀ y∈B.vertices, B.adjacent (e z) y → δ < |B.cost (e z) y-R|) :
    chartCutPair A R D a z ↔ chartCutPair B R D (e a) (e z) := by
  have h₁ := chart_neighborhood_maps A B e δ R hδ h a ha hg₁
  have h₂ := chart_neighborhood_maps A B e δ R hδ h z hz hg₂
  simp only [chartCutPair,←h₁,←h₂,card_map,mem_map]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨⟨z,ha,rfl⟩,hb,hc⟩
  · rintro ⟨⟨z',ha,he⟩,hb,hc⟩
    exact ⟨e.injective he ▸ ha,hb,hc⟩

theorem physical_cut_pair_iff_chart {V E : Type*} [DecidableEq V] [DecidableEq E]
    (N : WiredTransfer.Network V E) (low : E→Prop) (inc : V→Finset E)
    (A : CostPatch V) (G : SimpleGraph V) (R : ℝ) (D : ℕ) (u v : V)
    (hc : ∀ i j,G.Adj i j ↔ ∃ e, low e ∧ joins N i j e)
    (hn : ∀ i, i=u ∨ i=v → ∀ j,j∈chartNeighbours A i R ↔ G.Adj i j)
    (hi : ∀ i e,e∈inc i ↔ low e ∧ (N.head e=i ∨ N.tail e=i))
    (hu : ∀ i j e f,joins N i j e → joins N i j f → e=f) :
    (∃ e, degreeKeep N low (fun i => (inc i).card) D e ∧ joins N u v e) ↔
      chartCutPair A R D u v := by
  have h₁ := incident_count_matches_neighbors N low inc G u (hi u) (hc u) (hu u)
    (chartNeighbours A u R) (hn u (Or.inl rfl))
  have h₂ := incident_count_matches_neighbors N low inc G v (hi v) (hc v) (hu v)
    (chartNeighbours A v R) (hn v (Or.inr rfl))
  simp only [chartCutPair, hn u (Or.inl rfl), ←h₁, ←h₂, hc]
  constructor
  · rintro ⟨e,⟨hl,hh,ht⟩,he⟩
    refine ⟨⟨e,hl,he⟩,?_⟩
    rcases he with h|h
    · exact ⟨h.1 ▸ hh,h.2 ▸ ht⟩
    · exact ⟨h.1 ▸ ht,h.2 ▸ hh⟩
  · rintro ⟨⟨e,hl,he⟩,hh,ht⟩
    refine ⟨e,⟨hl,?_,?_⟩,he⟩
    · rcases he with h|h
      · exact h.1.symm ▸ hh
      · exact h.2.symm ▸ ht
    · rcases he with h|h
      · exact h.2.symm ▸ ht
      · exact h.1.symm ▸ hh

end MakWindow
