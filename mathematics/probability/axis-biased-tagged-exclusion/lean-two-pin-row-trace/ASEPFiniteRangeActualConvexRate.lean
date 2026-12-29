import ASEPFiniteRangeNearestZeroExtension
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def asepFiniteRangeConvexRate (D:Finset Site) (p q:ASEPFiniteRangePositiveRate D) (s:ℝ) (hs:0≤s) (hs1:s≤1):
    ASEPFiniteRangePositiveRate D where
  rate:=fun z=>(1-s)*p.rate z+s*q.rate z
  nonneg z:=add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (p.nonneg z)) (mul_nonneg hs (q.nonneg z))
  positive:=by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    by_cases h:s=0
    · simpa [h] using p.positive
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) p.positive.le) (mul_pos (lt_of_le_of_ne hs (Ne.symm h)) q.positive)
  reflectedPositive:=by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    by_cases h:s=0
    · simpa [h] using p.reflectedPositive
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) p.reflectedPositive.le) (mul_pos (lt_of_le_of_ne hs (Ne.symm h)) q.reflectedPositive)

theorem asepFiniteRangeRateCoreEnergyGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D) (f:asepFiniteRangeCommonCylinderCore):
    asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f=-(inner ℂ f.1 (asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD p f)).re:=by
  unfold asepFiniteRangeRateCoreEnergy actualPalmGraphEnergy
  rw [asepFiniteRangeCommonCylinderGraphLiftFirst]
  rfl

theorem asepFiniteRangeRateCoreGeneratorConvex (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p q:ASEPFiniteRangePositiveRate D) (s:ℝ) (hs:0≤s) (hs1:s≤1) (f:asepFiniteRangeCommonCylinderCore):
    asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1) f=
      ((1-s:ℝ):ℂ) • asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD p f+
        (s:ℂ) • asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD q f:=by
  obtain ⟨V,hV⟩:=f.2
  unfold asepFiniteRangeRateCoreGenerator
  rw [asepFiniteRangeCommonCylinderGeneratorExact _ _ _ _ _ _ _ _ _ V hV,
    asepFiniteRangeCommonCylinderGeneratorExact _ _ _ _ _ _ _ _ _ V hV,
    asepFiniteRangeCommonCylinderGeneratorExact _ _ _ _ _ _ _ _ _ V hV]
  change asepFiniteRangeCylinderGeneratorLp ρ D ((fun z=>(1-s)*p.rate z)+(fun z=>s*q.rate z)) V f.1 hV=_
  rw [asepFiniteRangeCylinderLpRateAdd,asepFiniteRangeCylinderLpRateSmul,asepFiniteRangeCylinderLpRateSmul]

theorem asepFiniteRangeRateCoreEnergyConvex (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p q:ASEPFiniteRangePositiveRate D) (s:ℝ) (hs:0≤s) (hs1:s≤1) (f:asepFiniteRangeCommonCylinderCore):
    asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1) f=
      (1-s)*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f+
      s*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f:=by
  rw [asepFiniteRangeRateCoreEnergyGenerator,asepFiniteRangeRateCoreGeneratorConvex,
    asepFiniteRangeRateCoreEnergyGenerator,asepFiniteRangeRateCoreEnergyGenerator,inner_add_right,inner_smul_right,inner_smul_right]
  simp [Complex.add_re,Complex.mul_re]
  ring

theorem asepFiniteRangeRateCoreEnergyNonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D) (f:asepFiniteRangeCommonCylinderCore):
    0≤asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f:=
  neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p.rate p.nonneg p.positive _
    (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p.rate p.nonneg p.positive f).2)

#print axioms asepFiniteRangeConvexRate
#print axioms asepFiniteRangeRateCoreEnergyGenerator
#print axioms asepFiniteRangeRateCoreGeneratorConvex
#print axioms asepFiniteRangeRateCoreEnergyConvex
#print axioms asepFiniteRangeRateCoreEnergyNonneg
end
end ASEPTwoPin
