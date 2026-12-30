import ASEP1DActualRankFluxL2Energy
import ASEP1DRankCorrectionZeroEnergyGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankFluxConstantB_general (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (L:ℤ):ℝ:=
  (S.card:ℝ)*(∑z∈S,rankFluxZWeight p z*((orderShiftRange z).card:ℝ)*2*((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2)*generalRankCost S p δ L
theorem rankFluxConstantB_nonneg_general (S:Finset ℤ) (p:ℤ→ℝ) (δ:ℝ) (L:ℤ):0≤rankFluxConstantB_general S p δ L:=by
  unfold rankFluxConstantB_general
  exact mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz=>by have H:=rankFluxZWeight_nonneg p z;positivity)) (generalRankCost_nonneg S p δ _)
theorem actualRankFlux_L2_energyBound_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*(∫η,(actualRankFlux S p F η)^2 ∂palmMeasure ρ hρ hρ1)≤
      rankFluxConstantA S p δ+rankFluxConstantB_general S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F:=by
  let μ:=palmMeasure ρ hρ hρ1
  let E:=markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F
  let K:=generalRankCost S p δ L
  let A:=fun z=>orderShiftRange z
  let H:=fun z v=>∫η,(gatedPhysicalRankCorrection η v z F 0)^2 ∂μ
  have hH(z:ℤ)(hz:z∈S)(v:ℤ):δ*H z v≤2*δ*(localRankJumpBound v z)^2+2*((A z).card:ℝ)^2*(L:ℝ)^2*(K*E):=
    gatedRankCorrection_zero_energy_general ρ hρ hρ1 S p hp δ hδ hControl L hL F hF C hC v z (fun h=>hS0 (h ▸ hz)) (hZ z hz)
  have H0:=actualRankFlux_sq_integral_le ρ hρ hρ1 S p F hF C hC
  change (∫η,(actualRankFlux S p F η)^2 ∂μ)≤(S.card:ℝ)*∑z∈S,rankFluxZWeight p z*∑v∈A z,H z v at H0
  apply (mul_le_mul_of_nonneg_left H0 hδ.le).trans
  rw [←mul_assoc,mul_comm δ _,mul_assoc,Finset.mul_sum]
  have hE:0≤(S.card:ℝ):=by positivity
  calc
    _≤(S.card:ℝ)*∑z∈S,rankFluxZWeight p z*∑v∈A z,(2*δ*(localRankJumpBound v z)^2+2*((A z).card:ℝ)^2*(L:ℝ)^2*(K*E)):=by
      apply mul_le_mul_of_nonneg_left _ hE
      apply Finset.sum_le_sum
      intro z hz
      rw [←mul_assoc,mul_comm δ _,mul_assoc,Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv=>hH z hz v) (rankFluxZWeight_nonneg p z)
    _=_:=by
      simp_rw [Finset.sum_add_distrib,mul_add,Finset.sum_const,nsmul_eq_mul]
      rw [Finset.sum_add_distrib,mul_add]
      unfold rankFluxConstantA rankFluxConstantB_general
      congr 1
      change _=(S.card:ℝ)*(∑z∈S,rankFluxZWeight p z*((A z).card:ℝ)*2*((A z).card:ℝ)^2*(L:ℝ)^2)*K*E
      have he:∑z∈S,rankFluxZWeight p z*(((A z).card:ℝ)*(2*((A z).card:ℝ)^2*(L:ℝ)^2*(K*E)))=
          ∑z∈S,(rankFluxZWeight p z*((A z).card:ℝ)*2*((A z).card:ℝ)^2*(L:ℝ)^2)*(K*E):=by
        apply Finset.sum_congr rfl;intros;ring
      rw [he,←Finset.sum_mul]
      ring
#print axioms rankFluxConstantB_general
#print axioms rankFluxConstantB_nonneg_general
#print axioms actualRankFlux_L2_energyBound_general
end
end ASEP1D
