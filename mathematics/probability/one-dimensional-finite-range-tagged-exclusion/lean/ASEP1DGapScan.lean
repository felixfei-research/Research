import ASEP1DTwoSidedGapPrefix
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def hasNext (η:ℤ→Bool) (k:ℤ):Prop:=∃n:ℕ,η (k+(n:ℤ))=true
def nextGap (η:ℤ→Bool) (k:ℤ):ℕ:=if h:hasNext η k then Nat.find h else 0
theorem hasNext_of_unbounded (η:ℤ→Bool) (hu:∀k:ℤ,∃x≥k,η x=true) (k:ℤ):hasNext η k:=by
  obtain ⟨x,hx,he⟩:=hu k
  refine ⟨(x-k).toNat,?_⟩
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hx)]
  convert he using 2 <;> omega
theorem nextGap_spec (η:ℤ→Bool) (k:ℤ) (h:hasNext η k):η (k+(nextGap η k:ℤ))=true:=by
  unfold nextGap;rw [dif_pos h];exact Nat.find_spec h
theorem nextGap_min (η:ℤ→Bool) (k:ℤ) (h:hasNext η k) (m:ℕ) (hm:m<nextGap η k):η (k+(m:ℤ))=false:=by
  unfold nextGap at hm
  rw [dif_pos h] at hm
  have H:=Nat.find_min h hm
  cases he:η (k+(m:ℤ))
  · rfl
  · exact False.elim (H he)
theorem nextGap_eq_iff (η:ℤ→Bool) (k:ℤ) (h:hasNext η k) (n:ℕ):
    nextGap η k=n↔η (k+(n:ℤ))=true ∧ ∀m<n,η (k+(m:ℤ))=false:=by
  constructor
  · intro he
    rw [←he]
    exact ⟨nextGap_spec η k h,fun m hm=>nextGap_min η k h m hm⟩
  · rintro ⟨hn,hm⟩
    unfold nextGap;rw [dif_pos h,Nat.find_eq_iff]
    refine ⟨hn,fun m hmn H=>?_⟩
    rw [hm m hmn] at H
    contradiction
def nextGapEvent (k:ℤ) (n:ℕ):Set (ℤ→Bool):={η|η (k+(n:ℤ))=true ∧ ∀m<n,η (k+(m:ℤ))=false}
theorem nextGapEvent_measurable (k:ℤ) (n:ℕ):MeasurableSet (nextGapEvent k n):=by
  have h:nextGapEvent k n=({η|η (k+(n:ℤ))=true}) ∩ ⋂m:ℕ, if m<n then {η|η (k+(m:ℤ))=false} else Set.univ:=by
    ext η
    simp only [nextGapEvent,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · rintro ⟨hn,hm⟩;refine ⟨hn,fun m=>?_⟩;split_ifs with h
      · exact hm m h
      · simp
    · rintro ⟨hn,hm⟩;refine ⟨hn,fun m h=>?_⟩
      simpa [h] using hm m
  rw [h]
  apply MeasurableSet.inter
  · change MeasurableSet ((fun η:ℤ→Bool=>η (k+(n:ℤ))) ⁻¹' {true})
    exact (measurable_pi_apply (k+(n:ℤ))) (measurableSet_singleton true)
  · apply MeasurableSet.iInter
    intro m;split_ifs
    · change MeasurableSet ((fun η:ℤ→Bool=>η (k+(m:ℤ))) ⁻¹' {false})
      exact (measurable_pi_apply (k+(m:ℤ))) (measurableSet_singleton false)
    · exact MeasurableSet.univ
theorem hasNext_measurableSet (k:ℤ):MeasurableSet {η|hasNext η k}:=by
  have h:{η|hasNext η k}=⋃n:ℕ,{η|η (k+(n:ℤ))=true}:=by ext η;simp [hasNext]
  rw [h]
  apply MeasurableSet.iUnion
  intro n
  change MeasurableSet ((fun η:ℤ→Bool=>η (k+(n:ℤ))) ⁻¹' {true})
  exact (measurable_pi_apply (k+(n:ℤ))) (measurableSet_singleton true)
theorem nextGap_measurable (k:ℤ):Measurable (fun η=>nextGap η k):=by
  apply measurable_to_countable'
  intro n
  have h:(fun η=>nextGap η k)⁻¹'{n}=
    nextGapEvent k n ∪ (if n=0 then {η|hasNext η k}ᶜ else ∅):=by
    ext η;simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union]
    by_cases hx:hasNext η k
    · rw [nextGap_eq_iff η k hx]
      simp [nextGapEvent,hx]
    · have he:nextGap η k=0:=dif_neg hx
      rw [he]
      have hn:η∉nextGapEvent k n:=fun h=>hx ⟨n,h.1⟩
      by_cases h0:n=0 <;> simp [h0,hx,hn,eq_comm]
  rw [h];apply MeasurableSet.union (nextGapEvent_measurable k n)
  split_ifs
  · exact (hasNext_measurableSet k).compl
  · exact MeasurableSet.empty
#print axioms hasNext_of_unbounded
#print axioms nextGap_spec
#print axioms nextGap_min
#print axioms nextGap_eq_iff
#print axioms nextGapEvent_measurable
#print axioms hasNext_measurableSet
#print axioms nextGap_measurable
end
end ASEP1D
