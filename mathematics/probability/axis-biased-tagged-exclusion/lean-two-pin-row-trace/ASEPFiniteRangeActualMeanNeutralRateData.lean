import ASEPFiniteRangeActualMatchedRateData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1200000

def asepFiniteRangeMatchedDifference (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p k|/2<M):Site→ℝ:=
  fun z=>p z-(asepFiniteRangeMatchedRateData D hD p M hM).rate z

theorem asepFiniteRangeCushionNonneg (D:Finset Site) (q:Site→ℝ) (z:Site):0≤asepFiniteRangeCushion D q z:=by
  by_cases hz:z∈D
  · exact (asepFiniteRangeCushionPositive D q z hz).1.trans' (by norm_num)
  · simp [asepFiniteRangeCushion,hz]

theorem asepFiniteRangeCushionedNonneg (D:Finset Site) (q:Site→ℝ) (hq:∀z,z∉D→0≤q z) (z:Site):0≤q z+asepFiniteRangeCushion D q z:=by
  by_cases hz:z∈D
  · exact (asepFiniteRangeCushionPositive D q z hz).2.trans' (by norm_num)
  · simpa [asepFiniteRangeCushion,hz] using hq z hz

def asepFiniteRangeCushionRateData (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D) (q:Site→ℝ):
    ASEPFiniteRangePositiveRate D where
  rate:=asepFiniteRangeCushion D q
  nonneg z:=asepFiniteRangeCushionNonneg D q z
  positive:=asepFiniteRangePositiveOnUnit D hD _ (fun z=>asepFiniteRangeCushionNonneg D q z)
    (fun z hz=>zero_lt_one.trans_le (asepFiniteRangeCushionPositive D q z (hD hz)).1)
  reflectedPositive:=asepFiniteRangeReflectedPositiveOnUnit D hD _ (fun z=>asepFiniteRangeCushionNonneg D q z)
    (fun z hz=>zero_lt_one.trans_le (asepFiniteRangeCushionPositive D q z (hD hz)).1)

def asepFiniteRangeCushionedRateData (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D) (q:Site→ℝ) (hq:∀z,z∉D→0≤q z):
    ASEPFiniteRangePositiveRate D where
  rate:=fun z=>q z+asepFiniteRangeCushion D q z
  nonneg z:=asepFiniteRangeCushionedNonneg D q hq z
  positive:=asepFiniteRangePositiveOnUnit D hD _ (fun z=>asepFiniteRangeCushionedNonneg D q hq z)
    (fun z hz=>zero_lt_one.trans_le (asepFiniteRangeCushionPositive D q z (hD hz)).2)
  reflectedPositive:=asepFiniteRangeReflectedPositiveOnUnit D hD _ (fun z=>asepFiniteRangeCushionedNonneg D q hq z)
    (fun z hz=>zero_lt_one.trans_le (asepFiniteRangeCushionPositive D q z (hD hz)).2)

theorem asepFiniteRangeMatchedDifferenceOutsideNonneg (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (p:Site→ℝ) (hp:∀z,0≤p z) (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p k|/2<M):
    ∀z,z∉D→0≤asepFiniteRangeMatchedDifference D hD p M hM z:=by
  intro z hz
  change 0≤p z-asepMatchedNearestRate (asepFiniteRangeRateMean D p) M z
  rw [asepMatchedNearestRateSupport _ _ _ (fun h=>hz (hD h)),sub_zero]
  exact hp z

theorem asepFiniteRangeActualMeanNeutralRateData (D:Finset Site) (hD:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:Site→ℝ) (hp:∀z,0≤p z) (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p k|/2<M):
    let q:=asepFiniteRangeMatchedDifference D hD p M hM
    let r:=asepFiniteRangeCushionRateData D hD q
    let t:=asepFiniteRangeCushionedRateData D hD q (asepFiniteRangeMatchedDifferenceOutsideNonneg D hD p hp M hM)
    (∀z,r.rate (-z)=r.rate z)∧(∀k,asepFiniteRangeRateMean D r.rate k=0∧asepFiniteRangeRateMean D t.rate k=0)∧
    (∀z,p z-(asepFiniteRangeMatchedRateData D hD p M hM).rate z=t.rate z-r.rate z):=by
  intro q r t
  have h:=asepFiniteRangeMeanZeroSplit D hSym q (asepFiniteRangeMeanNeutralDifference p D hD M)
  refine ⟨h.1,h.2.2,fun z=>?_⟩
  change q z=q z+asepFiniteRangeCushion D q z-asepFiniteRangeCushion D q z
  ring

#print axioms asepFiniteRangeCushionRateData
#print axioms asepFiniteRangeCushionedRateData
#print axioms asepFiniteRangeMatchedDifferenceOutsideNonneg
#print axioms asepFiniteRangeActualMeanNeutralRateData
end
end ASEPTwoPin
