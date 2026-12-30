import ASEP1DRankFluxDifferenceEnergy
import ASEP1DRankResolventEnergyGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankFlux_difference_energy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F G:(ℤ→Bool)→ℝ) (hF:Measurable F) (hG:Measurable G) (C D:ℝ) (hC:∀η,|F η|≤C) (hD:∀η,|G η|≤D):
    δ*(∫η,(actualRankFlux S p F η-actualRankFlux S p G η)^2 ∂palmMeasure ρ hρ hρ1)≤
      2*rankFluxConstantB_general S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) (fun x=>F x-G x):=by
  let μ:=palmMeasure ρ hρ hρ1
  let J:=actualRankFlux S p
  let E:=markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) (fun x=>F x-G x)
  let A:=rankFluxConstantA S p δ
  let B:=rankFluxConstantB_general S p δ L
  let I:=∫η,(J F η-J G η)^2 ∂μ
  let I0:=∫η,(J (fun _=>0) η)^2 ∂μ
  have hI:=actualRankFlux_difference_square_integrable ρ hρ hρ1 S p F G hF hG C D hC hD
  have hI0:=actualRankFlux_square_integrable ρ hρ hρ1 S p (fun _=>0) measurable_const 0 (fun _=>by simp)
  change δ*I≤2*B*E
  suffices H:δ*I-2*B*E≤0 by linarith
  apply squareScaleBound_nonpos _ (2*A+2*δ*I0)
  intro a
  let H:=fun x=>a*(F x-G x)
  have hM:Measurable H:=measurable_const.mul (hF.sub hG)
  have hB:∀x,|H x|≤|a| *(C+D):=fun x=>by unfold H;rw [abs_mul];exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hC x) (hD x))) (abs_nonneg _)
  have hJ:=actualRankFlux_square_integrable ρ hρ hρ1 S p H hM _ hB
  have Q:=actualRankFlux_L2_energyBound_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ H hM _ hB
  have e:∀η,J H η-J (fun _=>0) η=a*(J F η-J G η):=by
    intro η
    have T:=actualRankFlux_affine S p η F G a (-a)
    have h: H=(fun x=>a*F x+(-a)*G x):=funext fun x=>by unfold H;ring
    unfold J;rw [h,T];ring
  have Q2:(∫η,a^2*(J F η-J G η)^2 ∂μ)≤∫η,2*(J H η)^2+2*(J (fun _=>0) η)^2 ∂μ:=by
    apply integral_mono (hI.const_mul _) ((hJ.const_mul _).add (hI0.const_mul _))
    intro η
    change a^2*(J F η-J G η)^2≤2*(J H η)^2+2*(J (fun _=>0) η)^2
    rw [←mul_pow,←e]
    nlinarith only [sq_nonneg (J H η+J (fun _=>0) η)]
  rw [integral_const_mul,integral_add (hJ.const_mul _) (hI0.const_mul _),integral_const_mul,integral_const_mul] at Q2
  change a^2*I≤2*(∫η,(J H η)^2 ∂μ)+2*I0 at Q2
  have QE:markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) H=a^2*E:=markedFiniteEnergy_scale ρ hρ hρ1 S p _ _ _
  rw [QE] at Q
  change δ*(∫η,(J H η)^2 ∂μ)≤A+B*(a^2*E) at Q
  nlinarith only [mul_le_mul_of_nonneg_left Q2 hδ.le,Q]
#print axioms actualRankFlux_difference_energy_general
end
end ASEP1D
