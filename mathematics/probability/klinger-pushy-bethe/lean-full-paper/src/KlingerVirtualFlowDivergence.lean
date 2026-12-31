import KlingerVirtualFlowConserve

noncomputable section
open scoped BigOperators NNReal
namespace PushyBethe
variable {b k : ℕ} (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
local notation "G" => actualGeometry hb r (virtualPhysicalField hb r η)
local notation "V" => VirtualToken hb r η

def virtualIn (v : V) : Finset (G).Edge := ((G).tokenIncidence v.vertex).filter (fun e=>actualChild hb r _ e=v)

theorem mem_virtualIn (v : V) (e : (G).Edge) : e∈virtualIn hb r η v ↔ actualChild hb r _ e=v := by
  simp only [virtualIn,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨(G).mem_tokenIncidence.mpr (Or.inr ?_),h⟩
    change v.vertex=(actualChild hb r _ e).vertex
    rw [h]

theorem virtualIn_sum_child (v : V) (i : ℕ) (q : ℝ≥0) (hq : q≤1)
    (e : (G).Edge) (he : actualChild hb r _ e=v) :
    (∑ f∈virtualIn hb r η v,virtualEdgeCurrent hb r η i q hq f)=
      virtualLabelMass (b^(k+1)) η i q hq (virtualTokenLabel v) := by
  have hm := (mem_virtualIn hb r η v e).mpr he
  rw [Finset.sum_eq_single_of_mem e hm]
  · unfold virtualEdgeCurrent
    rw [he]
  · intro f hf hne
    exact False.elim (hne (actualChild_injective hb r _ ((mem_virtualIn hb r η v f).mp hf |>.trans he.symm)))

theorem virtualIn_empty_initial (v : V) (j : ℕ) (h : virtualTokenLabel v=[j]) :
    virtualIn hb r η v=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hchild := (mem_virtualIn hb r η v e).mp he
  have hh := (virtualSlot_spec hb r η e).2
  rw [hchild,h] at hh
  obtain ⟨i,_,w,hp,_⟩:=virtualToken_label_open hb r η e.val.1
  rw [hp] at hh
  have hl:=congrArg List.length hh
  simp at hl

theorem virtualDivergence_vertex (v : V) (i : ℕ) (q : ℝ≥0) (hq : q≤1) :
    (G).abstractDivergence (virtualEdgeCurrent hb r η i q hq) v.vertex =
      (∑ e∈virtualOut hb r η v,virtualEdgeCurrent hb r η i q hq e)-
      (∑ e∈virtualIn hb r η v,virtualEdgeCurrent hb r η i q hq e) := by
  classical
  unfold Geometry.abstractDivergence virtualOut virtualIn
  rw [Finset.sum_sub_distrib,Finset.sum_filter,Finset.sum_filter]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e he
  · have heq : v.vertex=(G).from e ↔ e.val.1=v := by
      change v.vertex=e.val.1.vertex ↔ e.val.1=v
      exact ⟨fun h=>(actualToken_vertex_inj hb r _ h).symm,fun h=>by rw [h]⟩
    by_cases h:e.val.1=v
    · rw [if_pos (heq.mpr h),if_pos h]
    · rw [if_neg (fun hh=>h (heq.mp hh)),if_neg h]
  · have heq : v.vertex=(G).to e ↔ actualChild hb r _ e=v := by
      change v.vertex=(actualChild hb r _ e).vertex ↔ actualChild hb r _ e=v
      exact ⟨fun h=>(actualToken_vertex_inj hb r _ h).symm,fun h=>by rw [h]⟩
    by_cases h:actualChild hb r _ e=v
    · rw [if_pos (heq.mpr h),if_pos h]
    · rw [if_neg (fun hh=>h (heq.mp hh)),if_neg h]

theorem virtual_flow_source (v0 : V) (i : ℕ) (h0 : virtualTokenLabel v0=[i])
    (q : ℝ≥0) (hq : q≤1) (h : 0<thinningMass (b^(k+1)) q hq (virtualRootField η i)) :
    ∀ a : Address, (G).abstractDivergence (virtualEdgeCurrent hb r η i q hq) a =
      if a=v0.vertex then 1 else 0 := by
  classical
  intro a
  by_cases hex : ∃ v : V,v.vertex=a
  · obtain ⟨v,rfl⟩:=hex
    rw [virtualDivergence_vertex hb r η v i q hq,virtualOut_sum]
    rcases actualToken_born_or_initial hb r (virtualPhysicalField hb r η) v with hin|⟨e,he⟩
    · obtain ⟨j,hj,hlabel⟩:=initial_label_exact hb r η v hin
      rw [virtualIn_empty_initial hb r η v j hlabel,Finset.sum_empty,sub_zero,hlabel]
      by_cases hj':j=i
      · subst j
        have hv:v=v0:=virtualTokenLabel_injective hb r η (hlabel.trans h0.symm)
        rw [hv,if_pos rfl]
        simp only [virtualLabelMass,if_true]
        exact abstractRayCurrent_root _ _ _ _ h
      · have hne:v.vertex≠v0.vertex := by
          intro hh
          have hv:=actualToken_vertex_inj hb r _ hh
          have hEq:=congrArg (virtualTokenLabel (hb:=hb) (r:=r) (η:=η)) hv
          rw [hlabel,h0] at hEq
          exact hj' (List.singleton_inj.mp hEq)
        simp [virtualLabelMass,hj',hne]
    · rw [virtualIn_sum_child hb r η v i q hq e he,sub_self]
      have hne:v.vertex≠v0.vertex := by
        intro hh
        have hv:=actualToken_vertex_inj hb r _ hh
        have hlabel := (virtualSlot_spec hb r η e).2
        rw [he,hv,h0] at hlabel
        obtain ⟨j,_,w,hp,_⟩:=virtualToken_label_open hb r η e.val.1
        rw [hp] at hlabel
        have hl:=congrArg List.length hlabel
        simp at hl
      rw [if_neg hne]
  · have hne : a≠v0.vertex := fun h=>hex ⟨v0,h.symm⟩
    rw [if_neg hne,Geometry.abstractDivergence]
    apply Finset.sum_eq_zero
    intro e he
    rcases (G).mem_tokenIncidence.mp he with he|he
    · exact False.elim (hex ⟨e.val.1,he.symm⟩)
    · exact False.elim (hex ⟨actualChild hb r _ e,he.symm⟩)

#print axioms virtual_flow_source
end PushyBethe
