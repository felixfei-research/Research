import KlingerVirtualFlowWeights
import PushyBetheActualRootedUnitFlow

noncomputable section
open scoped BigOperators NNReal
namespace PushyBethe
variable {b k : ℕ} (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)

local notation "G" => actualGeometry hb r (virtualPhysicalField hb r η)
local notation "V" => VirtualToken hb r η

def virtualOut (v : V) : Finset (G).Edge := ((G).tokenIncidence v.vertex).filter (fun e=>e.val.1=v)

theorem mem_virtualOut (v : V) (e : (G).Edge) : e∈virtualOut hb r η v ↔ e.val.1=v := by
  simp only [virtualOut,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨(G).mem_tokenIncidence.mpr (Or.inl ?_),h⟩
    change v.vertex=e.val.1.vertex
    rw [h]

def virtualSlot (e : (G).Edge) : ℕ := Classical.choose (virtualChild_label_exact hb r η e)

theorem virtualSlot_spec (e : (G).Edge) :
    virtualSlot hb r η e<b^(k+1) ∧
      virtualTokenLabel (actualChild hb r _ e)=virtualTokenLabel e.val.1++[virtualSlot hb r η e] :=
  Classical.choose_spec (virtualChild_label_exact hb r η e)

theorem virtualSlot_mem (v : V) (e : (G).Edge) (he : e∈virtualOut hb r η v) :
    virtualSlot hb r η e∈(Finset.range (b^(k+1))).filter
      (fun j=>η (Sum.inl (virtualTokenLabel v++[j]))=true) := by
  have hv: e.val.1=v := (mem_virtualOut hb r η v e).mp he
  have h:=virtualSlot_spec hb r η e
  have hbit := virtualTokenLabel_bit hb r η (actualChild hb r _ e)
  rw [h.2,hv] at hbit
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1,hbit⟩

theorem virtualOut_sum (v : V) (i : ℕ) (q : ℝ≥0) (hq : q≤1) :
    (∑ e∈virtualOut hb r η v,virtualEdgeCurrent hb r η i q hq e)=
      virtualLabelMass (b^(k+1)) η i q hq (virtualTokenLabel v) := by
  let S:=(Finset.range (b^(k+1))).filter (fun j=>η (Sum.inl (virtualTokenLabel v++[j]))=true)
  let f (j : ℕ) := virtualLabelMass (b^(k+1)) η i q hq (virtualTokenLabel v++[j])
  have he : (∑ e∈virtualOut hb r η v,virtualEdgeCurrent hb r η i q hq e)=∑ j∈S,f j := by
    apply Finset.sum_bij (fun e _=>virtualSlot hb r η e)
    · exact fun e he=>virtualSlot_mem hb r η v e he
    · intro e he e' he' hslot
      have hv: e.val.1=v := (mem_virtualOut hb r η v e).mp he
      have hv': e'.val.1=v := (mem_virtualOut hb r η v e').mp he'
      apply actualChild_injective hb r _
      apply virtualTokenLabel_injective hb r η
      rw [(virtualSlot_spec hb r η e).2,(virtualSlot_spec hb r η e').2,hv,hv',hslot]
    · intro j hj
      obtain ⟨hj,hbit⟩:=Finset.mem_filter.mp hj
      obtain ⟨e,he,hlabel⟩:=virtualChild_label_exists hb r η v j (Finset.mem_range.mp hj) hbit
      refine ⟨e,(mem_virtualOut hb r η v e).mpr he,?_⟩
      have hh := (virtualSlot_spec hb r η e).2
      rw [he,hlabel] at hh
      exact (List.singleton_inj.mp (List.append_cancel_left hh)).symm
    · intro e he
      unfold virtualEdgeCurrent f
      rw [(virtualSlot_spec hb r η e).2,(mem_virtualOut hb r η v e).mp he]
  rw [he]
  have hf : ∑ j∈S,f j=∑ j∈Finset.range (b^(k+1)),f j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hn
    have hfalse:η (Sum.inl (virtualTokenLabel v++[j]))=false := by
      cases hbit:η (Sum.inl (virtualTokenLabel v++[j])) with
      | false => rfl
      | true => exact False.elim (hn (Finset.mem_filter.mpr ⟨hj,hbit⟩))
    exact virtualLabelMass_zero_false _ η i q hq _ hfalse
  rw [hf]
  apply virtualLabelMass_conserve
  obtain ⟨j,hj,w,he,_⟩:=virtualToken_label_open hb r η v
  rw [he]; simp

#print axioms virtualOut_sum
end PushyBethe
