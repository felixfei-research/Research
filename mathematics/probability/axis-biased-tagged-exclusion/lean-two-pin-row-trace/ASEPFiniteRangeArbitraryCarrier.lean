import ASEPFiniteRangeMarkedTaggedKVVectorNondegenerateFCLTCovarianceData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeSymmetricCarrier (S:Finset Site):Finset Site:=
  S∪S.image (fun z=>-z)∪asepFiniteRangeUnitSupport

theorem asepFiniteRangeCarrierSubset (S:Finset Site):S⊆asepFiniteRangeSymmetricCarrier S:=by
  intro z hz
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)

theorem asepFiniteRangeCarrierUnit (S:Finset Site):asepFiniteRangeUnitSupport⊆asepFiniteRangeSymmetricCarrier S:=by
  intro z hz
  exact Finset.mem_union_right _ hz

theorem asepFiniteRangeCarrierNonzero (S:Finset Site) (hS:∀z∈S,z≠0):
    ∀z∈asepFiniteRangeSymmetricCarrier S,z≠0:=by
  intro z hz
  unfold asepFiniteRangeSymmetricCarrier at hz
  rcases Finset.mem_union.mp hz with hz|hz
  · rcases Finset.mem_union.mp hz with hz|hz
    · exact hS z hz
    · obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
      simpa using hS w hw
  · rw [asepUnitSupportExact] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> decide

theorem asepFiniteRangeUnitNegMem (z:Site): -z∈asepFiniteRangeUnitSupport↔z∈asepFiniteRangeUnitSupport:=by
  rw [asepUnitSupportExact]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor <;> intro hz
  · rcases hz with h|h|h|h
    all_goals have H:=congrArg Neg.neg h; simp at H; rw [H]; decide
  · rcases hz with rfl|rfl|rfl|rfl <;> decide

theorem asepFiniteRangeCarrierSymmetric (S:Finset Site) (z:Site):
    -z∈asepFiniteRangeSymmetricCarrier S↔z∈asepFiniteRangeSymmetricCarrier S:=by
  have H(w:Site):w∈S.image (fun z=>-z)↔-w∈S:=by
    constructor
    · intro h
      obtain ⟨v,hv,e⟩:=Finset.mem_image.mp h
      rw [←e,neg_neg];exact hv
    · intro h
      exact Finset.mem_image.mpr ⟨-w,h,neg_neg w⟩
  simp only [asepFiniteRangeSymmetricCarrier,Finset.mem_union,H,neg_neg,asepFiniteRangeUnitNegMem]
  tauto

def asepFiniteRangeCarrierRate (S:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z):ASEPFiniteRangePositiveRate (asepFiniteRangeSymmetricCarrier S):=by
  let D:=asepFiniteRangeSymmetricCarrier S
  let q:=fun z=>if z∈S then p z else 0
  have hq:∀z,0≤q z:=fun z=>by unfold q;split_ifs <;> simp [hp]
  have hsum:∑z∈D,q z=∑z∈S,p z:=by
    rw [←Finset.sum_subset (asepFiniteRangeCarrierSubset S) (fun z hz hzs=>by simp [q,hzs])]
    apply Finset.sum_congr rfl
    intro z hz
    simp [q,hz]
  refine ⟨q,hq,hsum.symm ▸ hpos,?_⟩
  rw [Finset.sum_image (fun a _ b _ h=>neg_injective h)]
  simp only [neg_neg]
  change 0<∑z∈D,q z
  rw [hsum]
  exact hpos

theorem asepFiniteRangeCarrierOriginalRate (S:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (z:Site) (hz:z∈S):
    (asepFiniteRangeCarrierRate S p hp hpos).rate z=p z:=by simp [asepFiniteRangeCarrierRate,hz]

theorem asepFiniteRangeCarrierAddedRateZero (S:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (z:Site) (hz:z∉S):
    (asepFiniteRangeCarrierRate S p hp hpos).rate z=0:=by simp [asepFiniteRangeCarrierRate,hz]

theorem asepFiniteRangeCarrierMean (S:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (k:Fin 2):
    asepFiniteRangeRateMean (asepFiniteRangeSymmetricCarrier S) (asepFiniteRangeCarrierRate S p hp hpos).rate k=
    asepFiniteRangeRateMean S p k:=by
  unfold asepFiniteRangeRateMean
  rw [←Finset.sum_subset (asepFiniteRangeCarrierSubset S) (fun z hz hzs=>by simp [asepFiniteRangeCarrierAddedRateZero S p hp hpos z hzs])]
  apply Finset.sum_congr rfl
  intro z hz
  rw [asepFiniteRangeCarrierOriginalRate S p hp hpos z hz]

#print axioms asepFiniteRangeSymmetricCarrier
#print axioms asepFiniteRangeCarrierNonzero
#print axioms asepFiniteRangeCarrierSymmetric
#print axioms asepFiniteRangeCarrierRate
#print axioms asepFiniteRangeCarrierMean
end
end ASEPTwoPin
