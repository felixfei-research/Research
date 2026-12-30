import ASEP1DAbsoluteMarkedPalmBridge
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1600000
def signedPositiveSteps (S:Finset ℤ) (p:ℤ→ℝ):Finset ℤ:=
  (S∪S.image (fun z=> -z)).filter (fun z=>labSignedPositive S p z)
theorem signedPositiveSteps_mem (S:Finset ℤ) (p:ℤ→ℝ) (z:ℤ):z∈signedPositiveSteps S p↔labSignedPositive S p z:=by
  unfold signedPositiveSteps labSignedPositive labPositiveSteps
  simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_image,Set.mem_setOf_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rcases h with h|h
    · exact Or.inl h.1
    · exact Or.inr ⟨-z,h.1,by simp⟩
def signedArrowAlphabet (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ):Finset (ℤ×ℤ):=
  Finset.Icc (-B) B ×ˢ signedPositiveSteps S p
def SignedMarkedStep (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) (η ξ:ℤ→Bool):Prop:=
  ∃u z:ℤ,(u,z)∈signedArrowAlphabet S p B∧z≠0∧palmOccupation η u=true∧
    palmOccupation η (u+z)=false∧ξ=markedArrowUpdate u z η
inductive SignedMarkedPath (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ):ℕ→(ℤ→Bool)→(ℤ→Bool)→Prop
  | nil (η:ℤ→Bool):SignedMarkedPath S p B 0 η η
  | cons {n:ℕ} {η ξ ζ:ℤ→Bool}:SignedMarkedStep S p B η ξ→SignedMarkedPath S p B n ξ ζ→SignedMarkedPath S p B (n+1) η ζ
theorem absoluteMarkedBoundedPath_palm (S:Finset ℤ) (p:ℤ→ℝ) (B:ℤ) {n:ℕ} {s t:AbsoluteMarkedState}
    (H:AbsoluteMarkedBoundedPath S p B n s t) (hs:|s.1|≤B):
    SignedMarkedPath S p (2*B) n (absolutePalm s) (absolutePalm t):=by
  induction H with
  | nil=>exact .nil _
  | @cons n s t w he hp ih=>
    obtain ⟨u,v,hu,hv,hE,hU,hV,hS,hT,hη⟩:=he
    obtain ⟨hOU,hOV,hP⟩:=absoluteMarkedStep_palm S p _ _ u v hE hU hV hS hT hη
    have ht:|t.1|≤B:=by rw [hT];split_ifs <;> assumption
    apply SignedMarkedPath.cons _ (ih ht)
    refine ⟨u-s.1,v-u,?_,by have h:=hE.1;omega,hOU,?_,hP⟩
    · unfold signedArrowAlphabet
      rw [Finset.mem_product,Finset.mem_Icc,←abs_le,signedPositiveSteps_mem]
      exact ⟨(abs_sub u s.1).trans (by omega),hE.2⟩
    · rwa [show u-s.1+(v-u)=v-s.1 by ring]
#print axioms signedPositiveSteps_mem
#print axioms absoluteMarkedBoundedPath_palm
end
end ASEP1D
