import ASEP1DActualTagPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def scanStart (η:ℤ→Bool):ℕ→ℤ
  | 0=>0
  | n+1=>scanStart η n+(nextGap η (scanStart η n):ℤ)+1
def rightGapSequence (η:ℤ→Bool) (n:ℕ):ℕ:=nextGap η (scanStart η n)
theorem scanStart_succ (η:ℤ→Bool) (n:ℕ):scanStart η (n+1)=scanStart η n+(rightGapSequence η n:ℤ)+1:=rfl
theorem scanStart_strictMono (η:ℤ→Bool):StrictMono (scanStart η):=by
  apply strictMono_nat_of_lt_succ
  intro n;rw [scanStart_succ];omega
theorem scanStart_sum (η:ℤ→Bool) (n:ℕ):scanStart η n=(gapTotalLength (rightGapSequence η) n:ℤ):=by
  induction n with
  | zero=>simp [scanStart,gapTotalLength]
  | succ n ih=>
    rw [scanStart_succ,ih]
    unfold gapTotalLength
    rw [Finset.sum_range_succ]
    push_cast
    ring
theorem gapSequence_endpoint (η:ℤ→Bool) (hu:∀k:ℤ,∃x≥k,η x=true) (n:ℕ):
    η (gapEndpoint (rightGapSequence η) n:ℤ)=true:=by
  have h:=nextGap_spec η (scanStart η n) (hasNext_of_unbounded η hu _)
  change η (scanStart η n+(rightGapSequence η n:ℤ))=true at h
  rw [scanStart_sum] at h
  simpa [gapEndpoint,gapTotalLength] using h
theorem gapSequence_between (η:ℤ→Bool) (hu:∀k:ℤ,∃x≥k,η x=true) (n j:ℕ) (hj:j<rightGapSequence η n):
    η (scanStart η n+(j:ℤ))=false:=
  nextGap_min η _ (hasNext_of_unbounded η hu _) j hj
theorem nextGap_variable_measurable {α:Type*} [MeasurableSpace α] (η:α→ℤ→Bool) (k:α→ℤ)
    (hη:Measurable η) (hk:Measurable k):Measurable (fun a=>nextGap (η a) (k a)):=by
  apply measurable_to_countable'
  intro n
  have h:(fun a=>nextGap (η a) (k a))⁻¹'{n}=
      ⋃z:ℤ,(k⁻¹'{z})∩((fun a=>nextGap (η a) z)⁻¹'{n}):=by
    ext a;simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro H;exact ⟨k a,rfl,H⟩
    · rintro ⟨z,hz,H⟩;simpa [hz] using H
  rw [h];apply MeasurableSet.iUnion
  intro z;exact (hk (measurableSet_singleton z)).inter (((nextGap_measurable z).comp hη) (measurableSet_singleton n))
theorem scanStart_measurable (n:ℕ):Measurable (fun η=>scanStart η n):=by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    simp only [scanStart]
    have hm:Measurable (fun η=>nextGap η (scanStart η n)):=nextGap_variable_measurable id _ measurable_id ih
    exact (ih.add ((measurable_of_countable (fun j:ℕ=>(j:ℤ))).comp hm)).add measurable_const
theorem rightGapSequence_measurable : Measurable rightGapSequence:=by
  apply measurable_pi_iff.mpr
  intro n
  exact nextGap_variable_measurable id _ measurable_id (scanStart_measurable n)
#print axioms scanStart_strictMono
#print axioms scanStart_sum
#print axioms gapSequence_endpoint
#print axioms gapSequence_between
#print axioms nextGap_variable_measurable
#print axioms scanStart_measurable
#print axioms rightGapSequence_measurable
end
end ASEP1D
