import ASEP1DCentralGapExitGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem centralGapExit_generator (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (h1:(1:ℤ)∈S)
    (K R:ℕ) (L:ℤ) (hL:1≤L) (hR:(K:ℤ)+L≤R) (hZ:∀z∈S,|z|≤L) (η:ℤ→Bool) (hη:labTwoSided η)
    (hN:L≤(gapSequence η 0:ℤ)) (hK:(gapSequence η 0:ℤ)<K):
    orderEnvGenerator S p (R:ℤ) L (centralGapExitQuadratic K R) η≤ -p 1:=by
  let A:=Finset.Icc (-((R:ℤ)+L)) ((R:ℤ)+L)
  have hA0:(0:ℤ)∈A:=by unfold A;rw [Finset.mem_Icc];omega
  have hb:orderPosition η 1=(gapSequence η 0:ℤ)+1:=by have Q:=orderPosition_step η 0;simpa [orderPosition_zero] using Q
  have hA1:orderPosition η 1∈A:=by unfold A;rw [Finset.mem_Icc];omega
  have hδ:∀z∈S,∑u∈A,(centralGapDelta η u z:ℝ)≤0:=by
    intro z hz
    have H:=centralGap_directionDrift η hη z (fun he=>hS (he ▸ hz)) ((hZ z hz).trans hN) A hA0 hA1
    exact_mod_cast H
  have hQ:∀z:ℤ,0≤∑u∈A,(centralGapDelta η u z:ℝ)^2:=fun z=>Finset.sum_nonneg fun u hu=>sq_nonneg _
  have hQ1:1≤∑u∈A,(centralGapDelta η u 1:ℝ)^2:=by
    have H:=centralGap_directionSquare η hη (by omega) A hA0
    exact_mod_cast H
  have hKreal:(gapSequence η 0:ℝ)<K:=by exact_mod_cast hK
  let c:=2*((K:ℝ)-(gapSequence η 0:ℝ))
  have hc:0≤c:=by unfold c;linarith
  have hQall:p 1≤∑z∈S,p z*∑u∈A,(centralGapDelta η u z:ℝ)^2:=by
    calc
      _≤p 1*∑u∈A,(centralGapDelta η u 1:ℝ)^2:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ1 (hp 1)
      _≤_:=Finset.single_le_sum (f:=fun z=>p z*∑u∈A,(centralGapDelta η u z:ℝ)^2) (fun z hz=>mul_nonneg (hp z) (hQ z)) h1
  have hDall:∑z∈S,p z*(c*∑u∈A,(centralGapDelta η u z:ℝ))≤0:=Finset.sum_nonpos fun z hz=>mul_nonpos_of_nonneg_of_nonpos (hp z) (mul_nonpos_of_nonneg_of_nonpos hc (hδ z hz))
  unfold orderEnvGenerator
  change (∑z∈S,p z*∑u∈A,(centralGapExitQuadratic K R (orderArrowUpdate η u z)-centralGapExitQuadratic K R η))≤_
  have e:∑z∈S,p z*∑u∈A,(centralGapExitQuadratic K R (orderArrowUpdate η u z)-centralGapExitQuadratic K R η)=
      (∑z∈S,p z*(c*∑u∈A,(centralGapDelta η u z:ℝ)))-(∑z∈S,p z*∑u∈A,(centralGapDelta η u z:ℝ)^2):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [←mul_sub]
    congr 1
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    exact centralGapExitQuadratic_delta K R L hR η hη u z (fun he=>hS (he ▸ hz)) (hZ z hz) hK
  rw [e]
  linarith
theorem centralGapExit_linearGenerator (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (K R:ℕ) (L:ℤ) (hL:1≤L) (hR:(K:ℤ)+L≤R) (hZ:∀z∈S,|z|≤L) (η:ℤ→Bool) (hη:labTwoSided η)
    (hN:L≤(gapSequence η 0:ℤ)) (hK:(gapSequence η 0:ℤ)<K):
    orderEnvGenerator S p (R:ℤ) L (centralGapClipped R) η≤0:=by
  let A:=Finset.Icc (-((R:ℤ)+L)) ((R:ℤ)+L)
  have hA0:(0:ℤ)∈A:=by unfold A;rw [Finset.mem_Icc];omega
  have hb:orderPosition η 1=(gapSequence η 0:ℤ)+1:=by have Q:=orderPosition_step η 0;simpa [orderPosition_zero] using Q
  have hA1:orderPosition η 1∈A:=by unfold A;rw [Finset.mem_Icc];omega
  unfold orderEnvGenerator
  apply Finset.sum_nonpos
  intro z hz
  apply mul_nonpos_of_nonneg_of_nonpos (hp z)
  change ∑u∈A,(centralGapClipped R (orderArrowUpdate η u z)-centralGapClipped R η)≤0
  have H:∑u∈A,(centralGapClipped R (orderArrowUpdate η u z)-centralGapClipped R η)=∑u∈A,(centralGapDelta η u z:ℝ):=
    Finset.sum_congr rfl fun u hu=>centralGapClipped_interior K R L hR η hη u z (fun he=>hS (he ▸ hz)) (hZ z hz) hK
  rw [H]
  exact_mod_cast centralGap_directionDrift η hη z (fun he=>hS (he ▸ hz)) ((hZ z hz).trans hN) A hA0 hA1
#print axioms centralGapExit_generator
#print axioms centralGapExit_linearGenerator
end
end ASEP1D
