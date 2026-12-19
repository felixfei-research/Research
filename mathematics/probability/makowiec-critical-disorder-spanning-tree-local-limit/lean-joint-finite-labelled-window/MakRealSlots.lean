import MakPhysicalRegularizationBudget
open Set Finset Filter
namespace MakWindow

noncomputable def finitePairPreimage {U V : Type*} (e : U ↪ V) (fallback : U) (u : V) : U := by
  classical
  exact if h : ∃ a,e a=u then h.choose else fallback

theorem preimage_read {U V : Type*} (e : U ↪ V) (fallback a : U) (u : V) (h : e a=u) :
    finitePairPreimage e fallback u=a := by
  classical
  have he : ∃ a,e a=u := ⟨a,h⟩
  unfold finitePairPreimage
  rw [dif_pos he]
  exact e.injective (he.choose_spec.trans h.symm)

noncomputable def completeFiberEdge {U : Type*} (A : CostPatch U) [DecidableEq U]
    (e : U ↪ PWVertex) (o : U) (z : PWVertex×PWVertex) : Sym2 U := by
  classical
  exact if z∈chartBondPairs A e then s(finitePairPreimage e o z.1,finitePairPreimage e o z.2)
    else s(o,o)

theorem complete_real_slot {U : Type*} [Fintype U] [DecidableEq U]
    (x : Sym2 U→ℝ) (b S : ℝ) (r : ℕ) (e : U ↪ PWVertex) (o : U)
    (z : PWVertex×PWVertex) :
    let A := completeCostPatch x S r o
    let f := completeFiberEdge A e o z
    let N := completeConductanceNetwork x b
    (N.head f∈A.vertices ∧ N.tail f∈A.vertices) ∧
    (z∈chartBondPairs A e →
      completeLow x S f ∧
      ((e (N.head f)=z.1 ∧ e (N.tail f)=z.2) ∨ (e (N.tail f)=z.1 ∧ e (N.head f)=z.2))) := by
  classical
  dsimp only
  let A := completeCostPatch x S r o
  let N := completeConductanceNetwork x b
  change (N.head (completeFiberEdge A e o z)∈A.vertices ∧ N.tail (completeFiberEdge A e o z)∈A.vertices) ∧ _
  by_cases hz : z∈chartBondPairs A e
  · obtain ⟨a,ha,c,hc,hea,hec,had,_⟩ := (chartBondPairs_mem A e z).mp hz
    have hs : completeFiberEdge A e o z=s(a,c) := by
      simp only [completeFiberEdge,hz,if_true,preimage_read _ _ _ _ hea,preimage_read _ _ _ _ hec]
    have hj : joins N a c (completeFiberEdge A e o z) := (complete_joins _ _ _ _ _).mpr hs
    have hL : completeLow x S (completeFiberEdge A e o z) :=
      ((complete_cut_joins x b S a c).mp had).choose_spec.1 |> fun hm => by
        obtain ⟨f,hf,hf'⟩ := (complete_cut_joins x b S a c).mp had
        have he := (complete_joins x b a c f).mp hf'
        rwa [he,←hs] at hf
    rcases hj with hh|hh
    · exact ⟨⟨hh.1.symm ▸ ha,hh.2.symm ▸ hc⟩,fun _ => ⟨hL,Or.inl ⟨hh.1 ▸ hea,hh.2 ▸ hec⟩⟩⟩
    · exact ⟨⟨hh.2.symm ▸ hc,hh.1.symm ▸ ha⟩,fun _ => ⟨hL,Or.inr ⟨hh.1 ▸ hea,hh.2 ▸ hec⟩⟩⟩
  · have hs : completeFiberEdge A e o z=s(o,o) := by simp [completeFiberEdge,hz]
    have hj : joins N o o (completeFiberEdge A e o z) := (complete_joins _ _ _ _ _).mpr hs
    have ho : o∈A.vertices := mem_walkBall.mpr ⟨.nil,by simp⟩
    rcases hj with h|h
    · exact ⟨⟨h.1.symm ▸ ho,h.2.symm ▸ ho⟩,fun h => (hz h).elim⟩
    · exact ⟨⟨h.2.symm ▸ ho,h.1.symm ▸ ho⟩,fun h => (hz h).elim⟩

noncomputable def pwitFiberEdge (gaps : PWVertex→ℕ→ℝ)
    (arr : ∀ v,Tendsto (fun k => pwCost gaps (v,k)) atTop atTop)
    (S : ℝ) (r : ℕ) (z : PWVertex×PWVertex) : PWEdge := by
  classical
  exact if h : ∃ f : PWEdge,pwHead f=z.1 ∧ pwTail f=z.2 ∨ pwTail f=z.1 ∧ pwHead f=z.2
    then h.choose else ([],0)

theorem pwit_real_slot (gaps : PWVertex→ℕ→ℝ)
    (arr : ∀ v,Tendsto (fun k => pwCost gaps (v,k)) atTop atTop)
    (S : ℝ) (r : ℕ) (z : PWVertex×PWVertex)
    (hz : z∈chartBondPairs (pwitCostPatch gaps arr S r []) (Function.Embedding.refl _)) :
    let f := pwitFiberEdge gaps arr S r z
    pwCost gaps f≤S ∧ (pwHead f=z.1 ∧ pwTail f=z.2 ∨ pwTail f=z.1 ∧ pwHead f=z.2) := by
  classical
  obtain ⟨a,ha,b,hb,hea,heb,had,_⟩ := (chartBondPairs_mem _ _ _).mp hz
  change a=z.1 at hea
  change b=z.2 at heb
  obtain ⟨f,hf,hfb⟩ := had
  rw [hea,heb] at hfb
  have he : ∃ f : PWEdge,pwHead f=z.1 ∧ pwTail f=z.2 ∨ pwTail f=z.1 ∧ pwHead f=z.2 := ⟨f,hfb⟩
  dsimp only
  unfold pwitFiberEdge
  rw [dif_pos he,pw_edge_unique _ f _ _ he.choose_spec hfb]
  exact ⟨hf,hfb⟩
end MakWindow
