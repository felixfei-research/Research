import BrownianSpanGapCount
open Set Filter Topology
namespace BrownianSpan

theorem lag_segment_preconnected (v w : Lag) :
    IsPreconnected {z : Lag | (v:ℝ)≤(z:ℝ) ∧ (z:ℝ)≤(w:ℝ)} := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' {z : Lag | (v:ℝ)≤(z:ℝ) ∧ (z:ℝ)≤(w:ℝ)} = Icc (v:ℝ) (w:ℝ) := by
    ext t; constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro ht
      exact ⟨⟨t,⟨v.property.1.trans ht.1,ht.2.trans w.property.2⟩⟩,ht,rfl⟩
  rw [he]
  exact isPreconnected_Icc

def LagComponent (U C : Set Lag) : Prop :=
  ∃ x∈U, C = connectedComponentIn U x

theorem component_data {U C : Set Lag} (hc : LagComponent U C) :
    C.Nonempty ∧ C ⊆ U ∧ IsPreconnected C := by
  obtain ⟨x,hx,rfl⟩ := hc
  exact ⟨⟨x,mem_connectedComponentIn hx⟩,connectedComponentIn_subset _ _,isPreconnected_connectedComponentIn⟩

theorem comp_left_closed {U C : Set Lag} (hc : LagComponent U C) :
    ∃ l : Lag, (l:ℝ)=sInf (Subtype.val '' C) ∧ l ∈ closure C := by
  obtain ⟨hn,_,_⟩ := component_data hc
  have hB : BddBelow (Subtype.val '' C) := ⟨0,by rintro _ ⟨x,hx,rfl⟩; exact x.property.1⟩
  have hl := csInf_mem_closure (hn.image Subtype.val) hB
  have hlU : sInf (Subtype.val '' C)∈timeUnit :=
    closure_minimal (by rintro _ ⟨x,hx,rfl⟩; exact x.property) isClosed_Icc hl
  refine ⟨⟨_,hlU⟩,rfl,?_⟩
  rwa [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]

theorem comp_right_closed {U C : Set Lag} (hc : LagComponent U C) :
    ∃ r : Lag, (r:ℝ)=sSup (Subtype.val '' C) ∧ r ∈ closure C := by
  obtain ⟨hn,_,_⟩ := component_data hc
  have hB : BddAbove (Subtype.val '' C) := ⟨1,by rintro _ ⟨x,hx,rfl⟩; exact x.property.2⟩
  have hr := csSup_mem_closure (hn.image Subtype.val) hB
  have hrU : sSup (Subtype.val '' C)∈timeUnit :=
    closure_minimal (by rintro _ ⟨x,hx,rfl⟩; exact x.property) isClosed_Icc hr
  refine ⟨⟨_,hrU⟩,rfl,?_⟩
  rwa [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]

theorem comp_left_zero_or_frontier {U C : Set Lag} (ho : IsOpen U)
    (hc : LagComponent U C) {l : Lag}
    (hl : (l:ℝ)=sInf (Subtype.val '' C)) (hlc : l∈closure C) :
    (l:ℝ)=0 ∨ l ∈ frontier U := by
  by_cases h0 : (l:ℝ)=0
  · exact Or.inl h0
  apply Or.inr
  obtain ⟨x,hx,hcx⟩ := hc
  obtain ⟨_,hCU,hpre⟩ := component_data ⟨x,hx,hcx⟩
  refine ⟨closure_mono hCU hlc,?_⟩
  rw [ho.interior_eq]
  intro hlu
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (ho.mem_nhds hlu)
  let δ := min (ε/2) ((l:ℝ)/2)
  have hp : 0<(l:ℝ) := lt_of_le_of_ne l.property.1 (Ne.symm h0)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδl : δ≤(l:ℝ)/2 := min_le_right _ _
  have hδε : δ≤ε/2 := min_le_left _ _
  let v : Lag := ⟨(l:ℝ)-δ,⟨by linarith,by linarith [l.property.2]⟩⟩
  let I := {z : Lag | (v:ℝ)≤(z:ℝ) ∧ (z:ℝ)≤(l:ℝ)}
  have hI : I⊆U := by
    intro z hz
    apply hball
    change dist (z:ℝ) (l:ℝ)<ε
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hz.2)]
    have hzv := hz.1
    change (l:ℝ)-δ ≤ (z:ℝ) at hzv
    linarith
  have hCl : IsPreconnected (insert l C) :=
    hpre.subset_closure (subset_insert _ _) (insert_subset hlc subset_closure)
  have hUnion := IsPreconnected.union l (mem_insert _ _) (show l∈I from ⟨by change (l:ℝ)-δ≤l; linarith,le_rfl⟩)
    hCl (lag_segment_preconnected v l)
  have hxC : x∈C := hcx ▸ mem_connectedComponentIn hx
  have hxU : x∈insert l C ∪ I := Or.inl (mem_insert_of_mem _ hxC)
  have hvU : v∈insert l C ∪ I := Or.inr ⟨le_rfl,by change (l:ℝ)-δ≤l; linarith⟩
  have hvC : v∈C := hcx ▸
    hUnion.subset_connectedComponentIn hxU (union_subset (insert_subset hlu hCU) hI) hvU
  have hB : BddBelow (Subtype.val '' C) := ⟨0,by rintro _ ⟨z,_,rfl⟩; exact z.property.1⟩
  have hmin := csInf_le hB (show (v:ℝ)∈Subtype.val '' C from ⟨v,hvC,rfl⟩)
  rw [← hl] at hmin
  change (l:ℝ)≤(l:ℝ)-δ at hmin
  linarith
end BrownianSpan
