import ASEP1DLargeGapDeterministicReady
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def vacancyFrontClipped (R:ℕ) (η:ℤ→Bool):ℝ:=centralGapClipped R (fun x=> !(η x))
theorem vacancyFrontClipped_support (R:ℕ):orderPhysicalSupport (R:ℤ) (vacancyFrontClipped R):=by
  intro η ξ h
  apply centralGapClipped_support
  intro x hx
  by_cases hx0:x=0
  · subst x;simp [palmOccupation]
  · have H:=h x hx
    simp [palmOccupation,hx0] at H ⊢
    rw [H]
theorem vacancyFrontClipped_measurable (R:ℕ):Measurable (vacancyFrontClipped R):=by
  apply (centralGapClipped_measurable R).comp
  exact measurable_pi_iff.mpr fun x=>(measurable_of_countable (fun b:Bool=> !b)).comp (measurable_pi_apply x)
theorem vacancyFrontClipped_bound (R:ℕ) (η:ℤ→Bool):|vacancyFrontClipped R η|≤R:=centralGapClipped_bound R _
def vacancyFrontNat (R:ℕ) (η:ℤ→Bool):ℕ:=nextGap (orderClamp (R:ℤ) (fun x=> !(η x))) 0
theorem vacancyFrontClipped_nat (R:ℕ) (η:ℤ→Bool):vacancyFrontClipped R η=(vacancyFrontNat R η:ℝ):=rfl
theorem vacancyFrontNat_le (R:ℕ) (η:ℤ→Bool):vacancyFrontNat R η≤R:=by
  have H:=vacancyFrontClipped_bound R η
  rw [vacancyFrontClipped_nat,abs_of_nonneg (by positivity)] at H
  exact_mod_cast H
theorem vacancyFrontNat_spec (R:ℕ) (η:ℤ→Bool) (h:vacancyFrontNat R η<R):palmOccupation η ((vacancyFrontNat R η:ℤ)+1)=false:=by
  let θ:=orderClamp (R:ℤ) (fun x=> !(η x))
  have H:=nextGap_spec θ 0 (hasNext_of_unbounded θ (orderClamp_twoSided _ _).1 0)
  change θ (0+(vacancyFrontNat R η:ℤ))=true at H
  rw [zero_add] at H
  unfold θ orderClamp at H
  have hb:|unsqueeze (vacancyFrontNat R η:ℤ)|≤(R:ℤ):=by rw [unsqueeze,if_pos (by positivity),abs_of_nonneg (by positivity)];omega
  rw [if_pos hb] at H
  unfold palmOccupation
  rw [if_neg (by omega),squeeze,if_pos (by omega)]
  have e:((vacancyFrontNat R η:ℤ)+1-1)=(vacancyFrontNat R η:ℤ):=by ring
  rw [e]
  simpa using H
theorem vacancyFrontNat_occupied (R:ℕ) (η:ℤ→Bool) (x:ℤ) (hx:0<x) (h: x≤(vacancyFrontNat R η:ℤ)):palmOccupation η x=true:=by
  let θ:=orderClamp (R:ℤ) (fun x=> !(η x))
  let i:ℕ:=(x-1).toNat
  have hi:(i:ℤ)=x-1:=Int.toNat_of_nonneg (by omega)
  have hi':i<vacancyFrontNat R η:=by omega
  have H:=nextGap_min θ 0 (hasNext_of_unbounded θ (orderClamp_twoSided _ _).1 0) i hi'
  rw [zero_add] at H
  unfold θ orderClamp at H
  have hb:|unsqueeze (i:ℤ)|≤(R:ℤ):=by rw [unsqueeze,if_pos (by positivity),abs_of_nonneg (by positivity),hi];have hR:=vacancyFrontNat_le R η;omega
  rw [if_pos hb] at H
  unfold palmOccupation
  rw [if_neg hx.ne',squeeze,if_pos hx,←hi]
  simpa using H
theorem vacancyFrontNat_le_of_vacant (R:ℕ) (η:ℤ→Bool) (x:ℤ) (hx:0<x) (hv:palmOccupation η x=false): (vacancyFrontNat R η:ℤ)<x:=by
  by_contra! h
  rw [vacancyFrontNat_occupied R η x hx h] at hv
  contradiction
#print axioms vacancyFrontClipped_support
#print axioms vacancyFrontClipped_measurable
#print axioms vacancyFrontClipped_nat
#print axioms vacancyFrontNat_le
#print axioms vacancyFrontNat_spec
#print axioms vacancyFrontNat_occupied
#print axioms vacancyFrontNat_le_of_vacant
end
end ASEP1D
