import ASEP1DVacancyFrontArrow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem vacancyFront_directionDrift (R Q:ℕ) (hQR:Q≤R) (η:ℤ→Bool) (hSolid:solidNeighborhood Q η) (L z:ℤ)
    (hL:0≤L) (hz:z≠0) (hZ:|z|≤L) (hLQ:L≤(Q:ℤ)) (hN:vacancyFrontNat R η<R):
    (∑u∈Finset.Icc (-((R:ℤ)+L)) ((R:ℤ)+L),(vacancyFrontClipped R (orderArrowUpdate η u z)-vacancyFrontClipped R η))≤ -(z:ℝ):=by
  let r:ℤ:=(vacancyFrontNat R η:ℤ)+1
  let A:=Finset.Icc (-((R:ℤ)+L)) ((R:ℤ)+L)
  have hA:r-z∈A:=by unfold A r;rw [Finset.mem_Icc];rw [abs_le] at hZ;omega
  have H:∀u∈A,vacancyFrontClipped R (orderArrowUpdate η u z)-vacancyFrontClipped R η≤ if u=r-z then -(z:ℝ) else 0:=by
    intro u hu
    have Q:=vacancyFront_arrow_le R Q hQR η hSolid u z hz (hZ.trans hLQ) hN
    rw [vacancyFrontClipped_nat,vacancyFrontClipped_nat]
    by_cases h:u=r-z
    · have H':u+z=r:=by omega
      rw [if_pos h,if_pos H'] at *
      exact_mod_cast Q
    · have H':u+z≠r:=by omega
      rw [if_neg h,if_neg H'] at *
      exact_mod_cast Q
  calc
    _≤∑u∈A,if u=r-z then -(z:ℝ) else 0:=Finset.sum_le_sum H
    _=-(z:ℝ):=by simp [hA]
theorem vacancyFront_generator (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (R Q:ℕ) (hQR:Q≤R)
    (η:ℤ→Bool) (hSolid:solidNeighborhood Q η) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hLQ:L≤(Q:ℤ))
    (hN:vacancyFrontNat R η<R):
    orderEnvGenerator S p (R:ℤ) L (vacancyFrontClipped R) η≤ -(∑z∈S,p z*(z:ℝ)):=by
  unfold orderEnvGenerator
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro z hz
  rw [←mul_neg]
  exact mul_le_mul_of_nonneg_left (vacancyFront_directionDrift R Q hQR η hSolid L z hL (fun h=>hS (h ▸ hz)) (hZ z hz) hLQ hN) (hp z)
#print axioms vacancyFront_directionDrift
#print axioms vacancyFront_generator
end
end ASEP1D
