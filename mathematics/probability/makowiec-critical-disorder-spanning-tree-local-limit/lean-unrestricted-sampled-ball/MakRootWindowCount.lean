import MakMarkedRootTransport
open Filter Finset
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem sum_chart_indicator_eq_count {I E : Type*} [Fintype I]
    (e : I↪E) (p : E→Prop) (q : I→Prop)
    (h : ∀ a,p a↔∃ i,e i=a ∧ q i) :
    (∑ i,if q i then (1:ℝ≥0∞) else 0) = ∑' a,if p a then (1:ℝ≥0∞) else 0 := by
  classical
  rw [tsum_eq_sum (s:=(Finset.univ : Finset I).map e),sum_map]
  · apply sum_congr rfl
    intro i _
    have he : p (e i) ↔ q i := by
      constructor
      · intro hp
        obtain ⟨j,hj,hh⟩ := (h _).mp hp
        exact (e.injective hj) ▸ hh
      · intro hq
        exact (h _).mpr ⟨i,rfl,hq⟩
    by_cases hp : q i <;> simp [he,hp]
  · intro a ha
    apply if_neg
    intro hp
    obtain ⟨i,hi,_⟩ := (h _).mp hp
    exact ha (mem_map.mpr ⟨i,mem_univ _,hi⟩)

def chartMarkedRootTest {W : Type*} [DecidableEq W] (Q : Finset (W×W))
    (m : {z // z∈Q}→Bool) (o : W) : ℕ := by
  classical
  exact ∑ i : {z // z∈Q}, if (i.val.1=o ∨ i.val.2=o) ∧ m i=true then 1 else 0

theorem complete_chart_sampled_root_count {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V→ℝ) (b S : ℝ) (r : ℕ) (hr : 1≤r) (o : V) (e : V↪PWVertex)
    (m : Sym2 V→Bool) :
    let N := completeConductanceNetwork x b
    let A := completeCostPatch x S r o
    let Q := chartBondPairs A e
    (chartMarkedRootTest Q (fun i => m (completeFiberEdge A e o i.val)) (e o):ℝ≥0∞) =
      ∑' f, if (completeLow x S f ∧ (N.head f=o ∨ N.tail f=o)) ∧ m f=true then 1 else 0 := by
  classical
  dsimp only
  let A := completeCostPatch x S r o
  let N := completeConductanceNetwork x b
  let Q := chartBondPairs A e
  let f : FiberIndex Q↪Sym2 V :=
    ⟨fun i => completeFiberEdge A e o i.val,finite_fiber_injections A e o Q rfl⟩
  unfold chartMarkedRootTest
  rw [Nat.cast_sum]
  simp_rw [apply_ite (fun n : ℕ => (n:ℝ≥0∞)),Nat.cast_one,Nat.cast_zero]
  suffices hEq : ∀ g, ((completeLow x S g ∧ (N.head g=o ∨ N.tail g=o)) ∧ m g=true) ↔
      ∃ i : FiberIndex Q, f i=g ∧ ((i.val.1=e o ∨ i.val.2=e o) ∧ m (f i)=true) by
    convert sum_chart_indicator_eq_count f _ _ hEq using 1
    · apply sum_congr rfl
      intro j _
      by_cases hh : (j.val.1=e o ∨ j.val.2=e o) ∧ m (completeFiberEdge (completeCostPatch x S r o) e o j.val)=true
      · simp [f,A,hh]
      · simp [f,A,hh]
    · apply tsum_congr
      intro j
      by_cases hh : (completeLow x S j ∧ (N.head j=o ∨ N.tail j=o)) ∧ m j=true
      · rw [if_pos hh,if_pos hh]
      · rw [if_neg hh,if_neg hh]
  intro g
  constructor
  · rintro ⟨⟨hL,hinc⟩,hm⟩
    let u := N.head g
    let v := N.tail g
    have hjoin : joins N u v g := Or.inl ⟨rfl,rfl⟩
    have hab : (completeCutGraph x S).Adj u v := (complete_cut_joins x b S u v).mpr ⟨g,hL,hjoin⟩
    have hos : o∈A.vertices := mem_walkBall.mpr ⟨.nil,by simp⟩
    have nei {z : V} (hz : (completeCutGraph x S).Adj o z) : z∈A.vertices :=
      mem_walkBall.mpr ⟨SimpleGraph.Walk.cons hz .nil, by simpa using hr⟩
    have hu : u∈A.vertices := by
      rcases hinc with h|h
      · change u=o at h
        rwa [h]
      · change v=o at h
        exact nei (h ▸ hab.symm)
    have hv : v∈A.vertices := by
      rcases hinc with h|h
      · change u=o at h
        exact nei (h ▸ hab)
      · change v=o at h
        rwa [h]
    have hh : Encodable.encode (e u)≠Encodable.encode (e v) :=
      fun h => hL.1 (e.injective (Encodable.encode_injective h))
    rcases lt_or_gt_of_ne hh with h|h
    · have hq : (e u,e v)∈Q := (chartBondPairs_mem A e _).mpr ⟨u,hu,v,hv,rfl,rfl,hab,h⟩
      have hf : f ⟨_,hq⟩=g := (complete_marked_patch_edge_read x b S r o e u v hq).trans
        ((complete_joins x b u v g).mp hjoin).symm
      exact ⟨⟨_,hq⟩,hf,hinc.elim (fun h => Or.inl (congrArg e h)) (fun h => Or.inr (congrArg e h)),hf.symm ▸ hm⟩
    · have hq : (e v,e u)∈Q := (chartBondPairs_mem A e _).mpr ⟨v,hv,u,hu,rfl,rfl,hab.symm,h⟩
      have hf : f ⟨_,hq⟩=g := (complete_marked_patch_edge_read x b S r o e v u hq).trans
        ((complete_joins x b v u g).mp (Or.inr ⟨rfl,rfl⟩)).symm
      exact ⟨⟨_,hq⟩,hf,hinc.elim (fun h => Or.inr (congrArg e h)) (fun h => Or.inl (congrArg e h)),hf.symm ▸ hm⟩
  · rintro ⟨i,rfl,hi,hm⟩
    have hh := (complete_real_slot x b S r e o i.val).2 i.property
    refine ⟨⟨hh.1,?_⟩,hm⟩
    rcases hh.2 with h|h <;> rcases hi with hi|hi
    · exact Or.inl (e.injective (h.1.trans hi))
    · exact Or.inr (e.injective (h.2.trans hi))
    · exact Or.inr (e.injective (h.1.trans hi))
    · exact Or.inl (e.injective (h.2.trans hi))

theorem pwit_chart_sampled_root_count
    (g : PWVertex→ℕ→ℝ) (b S : ℝ) (r : ℕ) (hr : 1≤r)
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost g (v,k))))
    (m : PWEdge→Bool) :
    let N := pwNetwork g b hs
    let A := pwitCostPatch g arr S r []
    let Q := chartBondPairs A (Function.Embedding.refl _)
    (chartMarkedRootTest Q (fun i => m (realPWITBond i.val)) []:ℝ≥0∞) =
      ∑' f, if (pwCost g f≤S ∧ (N.head f=[] ∨ N.tail f=[])) ∧ m f=true then 1 else 0 := by
  classical
  dsimp only
  let A := pwitCostPatch g arr S r []
  let N := pwNetwork g b hs
  let Q := chartBondPairs A (Function.Embedding.refl _)
  let f : FiberIndex Q↪PWEdge :=
    ⟨fun i => realPWITBond i.val,pwit_fiber_injections g arr S r Q rfl⟩
  unfold chartMarkedRootTest
  rw [Nat.cast_sum]
  simp_rw [apply_ite (fun n : ℕ => (n:ℝ≥0∞)),Nat.cast_one,Nat.cast_zero]
  suffices hEq : ∀ k, ((pwCost g k≤S ∧ (N.head k=[] ∨ N.tail k=[])) ∧ m k=true) ↔
      ∃ i : FiberIndex Q, f i=k ∧ ((i.val.1=[] ∨ i.val.2=[]) ∧ m (f i)=true) by
    convert sum_chart_indicator_eq_count f _ _ hEq using 1
    · apply sum_congr rfl
      intro j _
      by_cases hh : (j.val.1=[] ∨ j.val.2=[]) ∧ m (realPWITBond j.val)=true
      · simp [f,hh]
      · simp [f,hh]
    · apply tsum_congr
      intro j
      by_cases hh : (pwCost g j≤S ∧ (N.head j=[] ∨ N.tail j=[])) ∧ m j=true
      · rw [if_pos hh,if_pos hh]
      · rw [if_neg hh,if_neg hh]
  intro k
  constructor
  · rintro ⟨⟨hL,hinc⟩,hm⟩
    let u := pwHead k
    let v := pwTail k
    have hv' : v≠[] := by
      intro hk
      have h := pw_head_tail_length k
      change v.length=u.length+1 at h
      rw [hk] at h
      simp at h
    have hu' : u=[] := hinc.resolve_right hv'
    have hab : (pwCostGraph g S).Adj u v := ⟨k,hL,Or.inl ⟨rfl,rfl⟩⟩
    have hos : []∈A.vertices :=
      (actual_windowBall_iff _ (pwCostGraph_localfinite g S arr) r _ _).mpr ⟨.nil,by simp⟩
    have hu : u∈A.vertices := hu'.symm ▸ hos
    have hv : v∈A.vertices :=
      (actual_windowBall_iff _ (pwCostGraph_localfinite g S arr) r _ _).mpr
        ⟨.cons (hu' ▸ hab) .nil,by simpa using hr⟩
    have hh : Encodable.encode u≠Encodable.encode v := fun h => hv' ((Encodable.encode_injective h).symm.trans hu')
    rcases lt_or_gt_of_ne hh with h|h
    · have hq : (u,v)∈Q := (chartBondPairs_mem A (Function.Embedding.refl _) _).mpr ⟨u,hu,v,hv,rfl,rfl,hab,h⟩
      have read := (pwit_real_slot g arr S r (u,v) hq).2
      have hf : f ⟨_,hq⟩=k := pw_edge_unique _ _ u v read (Or.inl ⟨rfl,rfl⟩)
      exact ⟨⟨_,hq⟩,hf,Or.inl hu',hf.symm ▸ hm⟩
    · have hq : (v,u)∈Q := (chartBondPairs_mem A (Function.Embedding.refl _) _).mpr ⟨v,hv,u,hu,rfl,rfl,hab.symm,h⟩
      have read := (pwit_real_slot g arr S r (v,u) hq).2
      have hf : f ⟨_,hq⟩=k := pw_edge_unique _ _ v u read (Or.inr ⟨rfl,rfl⟩)
      exact ⟨⟨_,hq⟩,hf,Or.inr hu',hf.symm ▸ hm⟩
  · rintro ⟨i,rfl,hi,hm⟩
    have hh := pwit_real_slot g arr S r i.val i.property
    refine ⟨⟨hh.1,?_⟩,hm⟩
    rcases hh.2 with h|h <;> rcases hi with hi|hi
    · exact Or.inl (h.1.trans hi)
    · exact Or.inr (h.2.trans hi)
    · exact Or.inr (h.1.trans hi)
    · exact Or.inl (h.2.trans hi)
end MakWindow
