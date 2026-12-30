import ASEP1DVacancyFrontDeterministicReady
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem reflectConfig_palm (η:ℤ→Bool) (x:ℤ):palmOccupation (reflectConfig η) x=palmOccupation η (-x):=by
  by_cases h:x=0
  · subst x;simp [palmOccupation]
  · have hneg:-x≠0:=by omega
    unfold palmOccupation
    rw [if_neg h,if_neg hneg]
    unfold reflectConfig
    change η (-1-squeeze x)=η (squeeze (-x))
    unfold squeeze
    split_ifs <;> congr 1 <;> omega
theorem reflectConfig_solid (Q:ℕ) (η:ℤ→Bool):solidNeighborhood Q (reflectConfig η)↔solidNeighborhood Q η:=by
  unfold solidNeighborhood
  constructor
  · intro H x hx
    have E:=H (-x) (by simpa using hx)
    rw [reflectConfig_palm,neg_neg] at E
    exact E
  · intro H x hx
    rw [reflectConfig_palm]
    exact H (-x) (by simpa using hx)
theorem reflectConfig_solidArrow (η:ℤ→Bool) (u z:ℤ) (Q:ℕ) (hZ:|z|≤(Q:ℤ)) (hSolid:solidNeighborhood Q η):
    reflectConfig (orderArrowUpdate η u z)=orderArrowUpdate (reflectConfig η) (-u) (-z):=by
  have hs:solidNeighborhood Q (reflectConfig η):=(reflectConfig_solid Q η).mpr hSolid
  have hZ':|-z|≤(Q:ℤ):=by simpa using hZ
  have hG:(palmOccupation (reflectConfig η) (-u)=true∧palmOccupation (reflectConfig η) (-u+ -z)=false)↔(palmOccupation η u=true∧palmOccupation η (u+z)=false):=by
    rw [reflectConfig_palm,reflectConfig_palm,neg_neg]
    rw [show -(-u+ -z)=u+z by ring]
  by_cases h:palmOccupation η u=true∧palmOccupation η (u+z)=false
  · have h':=hG.mpr h
    funext x
    have e:∀θ:ℤ→Bool,palmOccupation θ (unsqueeze x)=θ x:=by
      intro θ
      unfold palmOccupation
      have H:unsqueeze x≠0:=by unfold unsqueeze;split_ifs <;> omega
      rw [if_neg H,squeeze_unsqueeze]
    rw [←e (reflectConfig (orderArrowUpdate η u z)),←e (orderArrowUpdate (reflectConfig η) (-u) (-z)),reflectConfig_palm]
    rw [solidArrow_palmUpdate η u z Q hZ hSolid h.1 h.2,solidArrow_palmUpdate (reflectConfig η) (-u) (-z) Q hZ' hs h'.1 h'.2]
    unfold ordinaryJump
    rw [reflectConfig_palm]
    have h1:-unsqueeze x=u+z↔unsqueeze x= -u+ -z:=by omega
    have h2:-unsqueeze x=u↔unsqueeze x= -u:=by omega
    simp [h1,h2]
  · rw [show orderArrowUpdate η u z=η by unfold orderArrowUpdate;rw [if_neg h],show orderArrowUpdate (reflectConfig η) (-u) (-z)=reflectConfig η by unfold orderArrowUpdate;rw [if_neg (fun H=>h (hG.mp H))]]
def leftVacancyFrontClipped (R:ℕ) (η:ℤ→Bool):ℝ:=vacancyFrontClipped R (reflectConfig η)
theorem leftVacancyFrontClipped_support (R:ℕ):orderPhysicalSupport (R:ℤ) (leftVacancyFrontClipped R):=by
  intro η ξ h
  apply vacancyFrontClipped_support
  intro x hx
  rw [reflectConfig_palm,reflectConfig_palm]
  exact h (-x) (by simpa using hx)
theorem leftVacancyFrontClipped_measurable (R:ℕ):Measurable (leftVacancyFrontClipped R):=(vacancyFrontClipped_measurable R).comp reflectConfig_measurable
theorem leftVacancyFrontClipped_bound (R:ℕ) (η:ℤ→Bool):|leftVacancyFrontClipped R η|≤R:=vacancyFrontClipped_bound R _
theorem leftVacancyFront_directionDrift (R Q:ℕ) (hQR:Q≤R) (η:ℤ→Bool) (hSolid:solidNeighborhood Q η) (L z:ℤ)
    (hL:0≤L) (hz:z≠0) (hZ:|z|≤L) (hLQ:L≤(Q:ℤ)) (hN:vacancyFrontNat R (reflectConfig η)<R):
    (∑u∈Finset.Icc (-((R:ℤ)+L)) ((R:ℤ)+L),(leftVacancyFrontClipped R (orderArrowUpdate η u z)-leftVacancyFrontClipped R η))≤ (z:ℝ):=by
  let A:=Finset.Icc (-((R:ℤ)+L)) ((R:ℤ)+L)
  have hA:∀u:ℤ,-u∈A↔u∈A:=by intro u;unfold A;rw [Finset.mem_Icc,Finset.mem_Icc];omega
  have E:∑u∈A,(leftVacancyFrontClipped R (orderArrowUpdate η u z)-leftVacancyFrontClipped R η)=
    ∑u∈A,(vacancyFrontClipped R (orderArrowUpdate (reflectConfig η) u (-z))-vacancyFrontClipped R (reflectConfig η)):=by
    apply Finset.sum_bij (fun u _=> -u)
    · intro u hu;exact (hA u).mpr hu
    · intro a ha b hb h;omega
    · intro b hb;exact ⟨-b,(hA b).mpr hb,by simp⟩
    · intro u hu;unfold leftVacancyFrontClipped;rw [reflectConfig_solidArrow η u z Q (hZ.trans hLQ) hSolid]
  change ∑u∈A,(leftVacancyFrontClipped R (orderArrowUpdate η u z)-leftVacancyFrontClipped R η)≤_
  rw [E]
  have H:=vacancyFront_directionDrift R Q hQR (reflectConfig η) ((reflectConfig_solid Q η).mpr hSolid) L (-z) hL (by omega) (by simpa using hZ) hLQ hN
  simpa [A] using H
theorem leftVacancyFront_generator (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (R Q:ℕ) (hQR:Q≤R)
    (η:ℤ→Bool) (hSolid:solidNeighborhood Q η) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hLQ:L≤(Q:ℤ))
    (hN:vacancyFrontNat R (reflectConfig η)<R):
    orderEnvGenerator S p (R:ℤ) L (leftVacancyFrontClipped R) η≤ ∑z∈S,p z*(z:ℝ):=by
  unfold orderEnvGenerator
  apply Finset.sum_le_sum
  intro z hz
  exact mul_le_mul_of_nonneg_left (leftVacancyFront_directionDrift R Q hQR η hSolid L z hL (fun h=>hS (h ▸ hz)) (hZ z hz) hLQ hN) (hp z)
#print axioms reflectConfig_palm
#print axioms reflectConfig_solid
#print axioms reflectConfig_solidArrow
#print axioms leftVacancyFrontClipped_support
#print axioms leftVacancyFrontClipped_measurable
#print axioms leftVacancyFrontClipped_bound
#print axioms leftVacancyFront_directionDrift
#print axioms leftVacancyFront_generator
end
end ASEP1D
