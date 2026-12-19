import MakChartSampledBall
open Finset Filter
open scoped Topology
namespace MakWindow
open WiredTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem endpoints_iff_joins {U F : Type*} [DecidableEq U] [DecidableEq F] (N : Network U F) (f : F) (a c : U) :
    endpoints N f a c ↔ joins N a c f := by
  unfold endpoints joins
  tauto

theorem complete_marked_patch_edge_read
    (x : Sym2 V→ℝ) (b S : ℝ) (r : ℕ) (o : V) (e : V↪PWVertex)
    (a c : V) (h : (e a,e c)∈chartBondPairs (completeCostPatch x S r o) e) :
    completeFiberEdge (completeCostPatch x S r o) e o (e a,e c) = s(a,c) := by
  simp only [completeFiberEdge,h,if_true,preimage_read e o a _ rfl,preimage_read e o c _ rfl]

theorem complete_sampled_chart_adj
    (x : Sym2 V→ℝ) (b S : ℝ) (r : ℕ) (o : V) (e : V↪PWVertex)
    (m : Sym2 V→Bool) (hDiag : ∀ a,m s(a,a)=false) (a c : V)
    (ha : a∈(completeCostPatch x S r o).vertices) (hc : c∈(completeCostPatch x S r o).vertices) :
    markedChartAdj (chartBondPairs (completeCostPatch x S r o) e)
      (fun i => m (completeFiberEdge (completeCostPatch x S r o) e o i.val)) (e a) (e c) ↔
      sampledCutAdj (completeConductanceNetwork x b) x m S a c := by
  classical
  let G a c := sampledCutAdj (completeConductanceNetwork x b) x m S a c
  have hRead (a c : V) : G a c ↔ m s(a,c)=true ∧ x s(a,c)≤S := by
    constructor
    · rintro ⟨f,hf,hm,hx⟩
      rw [(complete_joins x b a c f).mp ((endpoints_iff_joins _ _ _ _).mp hf)] at hm hx
      exact ⟨hm,hx⟩
    · rintro ⟨hm,hx⟩
      exact ⟨_, (endpoints_iff_joins _ _ _ _).mpr ((complete_joins x b a c _).mpr rfl),hm,hx⟩
  have hA (a c : V) : G a c→(completeCostPatch x S r o).adjacent a c := by
    intro h
    obtain ⟨hm,hx⟩ := (hRead a c).mp h
    refine ⟨?_,hx⟩
    rintro rfl
    rw [hDiag] at hm
    contradiction
  apply markedChart_adj_iff _ e G _ _ hA _ _ ha hc
  · intro a c h
    have hh : s(a,c)=s(c,a) := by exact Sym2.eq_swap
    simpa only [←hh] using ((hRead c a).mpr (by simpa only [←hh] using (hRead a c).mp h))
  · intro a h
    have hm := ((hRead a a).mp h).1
    simp [hDiag] at hm
  · intro a ha' c hc' hz
    rw [complete_marked_patch_edge_read x b S r o e a c hz,hRead]
    obtain ⟨u,_,v,_,hu,hv,hG,_⟩ := (chartBondPairs_mem _ _ _).mp hz
    have hh : (completeCostPatch x S r o).adjacent a c :=
      (e.injective hu) ▸ (e.injective hv) ▸ hG
    exact ⟨fun h => ⟨h,hh.2⟩,And.left⟩

theorem pwit_sampled_chart_adj
    (g : PWVertex→ℕ→ℝ) (b S : ℝ) (r : ℕ)
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost g (v,k))))
    (m : PWEdge→Bool) (a c : PWVertex)
    (ha : a∈(pwitCostPatch g arr S r []).vertices) (hc : c∈(pwitCostPatch g arr S r []).vertices) :
    markedChartAdj (chartBondPairs (pwitCostPatch g arr S r []) (Function.Embedding.refl _))
      (fun i => m (realPWITBond i.val)) a c ↔
      sampledCutAdj (pwNetwork g b hs) (pwCost g) m S a c := by
  classical
  let G a c := sampledCutAdj (pwNetwork g b hs) (pwCost g) m S a c
  apply markedChart_adj_iff _ (Function.Embedding.refl _) G _ _ _ _ _ ha hc
  · rintro a c ⟨f,h,hm,hS⟩
    exact ⟨f,h.elim (fun h => Or.inr h) (fun h => Or.inl h),hm,hS⟩
  · rintro a ⟨f,h,_,_⟩
    have hN := pw_head_tail_length f
    rcases h with h|h <;> change (pwHead f=a ∧ pwTail f=a) at h <;> rw [h.1,h.2] at hN <;> omega
  · rintro a c ⟨f,h,_,hS⟩
    exact ⟨f,hS,(endpoints_iff_joins _ _ _ _).mp h⟩
  · intro a _ c _ hz
    have hr := pwit_real_slot g arr S r (a,c) hz
    simp only [pwitFiberEdge_eq_real] at hr
    constructor
    · intro hm
      exact ⟨realPWITBond (a,c),(endpoints_iff_joins _ _ _ _).mpr hr.2,hm,hr.1⟩
    · rintro ⟨f,hf,hm,_⟩
      exact (pw_edge_unique _ _ a c ((endpoints_iff_joins _ _ _ _).mp hf) hr.2) ▸ hm

end MakWindow
