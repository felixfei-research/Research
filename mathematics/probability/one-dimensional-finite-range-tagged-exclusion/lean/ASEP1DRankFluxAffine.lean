import ASEP1DRankResolventEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gatedRankCorrection_affine (η:ℤ→Bool) (u z j:ℤ) (F G:(ℤ→Bool)→ℝ) (a b:ℝ):
    gatedPhysicalRankCorrection η u z (fun x=>a*F x+b*G x) j=
      a*gatedPhysicalRankCorrection η u z F j+b*gatedPhysicalRankCorrection η u z G j+
        (1-a-b)*gatedPhysicalRankCorrection η u z (fun _=>0) j:=by
  unfold gatedPhysicalRankCorrection physicalRankCorrection
  split_ifs <;> ring
theorem gatedRankFlux_affine (η:ℤ→Bool) (u z j:ℤ) (F G:(ℤ→Bool)→ℝ) (a b:ℝ):
    gatedPhysicalRankFlux η u z (fun x=>a*F x+b*G x) j=
      a*gatedPhysicalRankFlux η u z F j+b*gatedPhysicalRankFlux η u z G j+
        (1-a-b)*gatedPhysicalRankFlux η u z (fun _=>0) j:=by
  simp only [gatedPhysicalRankFlux_sum]
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs
  · exact gatedRankCorrection_affine η u z i F G a b
  · ring
theorem actualRankFlux_affine (S:Finset ℤ) (p:ℤ→ℝ) (η:ℤ→Bool) (F G:(ℤ→Bool)→ℝ) (a b:ℝ):
    actualRankFlux S p (fun x=>a*F x+b*G x) η=
      a*actualRankFlux S p F η+b*actualRankFlux S p G η+
        (1-a-b)*actualRankFlux S p (fun _=>0) η:=by
  unfold actualRankFlux
  simp_rw [gatedRankFlux_affine,Finset.sum_add_distrib,←Finset.mul_sum]
  simp_rw [mul_add,Finset.sum_add_distrib]
  congr 1 <;> try congr 1 <;> try (rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring)
#print axioms gatedRankCorrection_affine
#print axioms gatedRankFlux_affine
#print axioms actualRankFlux_affine
end
end ASEP1D
