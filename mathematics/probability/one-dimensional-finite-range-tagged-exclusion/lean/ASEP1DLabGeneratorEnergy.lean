import ASEP1DLabWeightedBlockCenteredDual
import ASEP1DLineGeneratorEnergyIdentity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labArrowSquare (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),(F (labArrowUpdate η u z)-F η)^2

theorem labGenerator_squareIdentity (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):
    labEnvGenerator S p R L (fun η=>F η^2) η-2*(F η*labEnvGenerator S p R L F η)=labArrowSquare S p R L F η:=by
  unfold labEnvGenerator labArrowSquare
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  ring
theorem labGenerator_energyIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ)
    (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫η,labArrowSquare S p R L F η ∂palmMeasure ρ hρ hρ1)=-2*(∫η,F η*labEnvGenerator S p R L F η ∂palmMeasure ρ hρ hρ1):=by
  let μ:=palmMeasure ρ hρ hρ1
  let G:=labEnvGenerator S p R L F
  let F2:=fun η=>F η^2
  let H:=labEnvGenerator S p R L F2
  have hG:Measurable G:=labEnvGenerator_measurable S p R L F hM
  have hF2M:Measurable F2:=hM.pow_const 2
  have hF2b:∀η,|F2 η|≤C^2:=by
    intro η;unfold F2;rw [abs_of_nonneg (sq_nonneg _)];nlinarith [hC η,abs_nonneg (F η),sq_abs (F η)]
  have hF2:labPhysicalSupport R F2:=by intro η ξ h;unfold F2;rw [hF η ξ h]
  let K:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  let K2:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C^2)
  have hGb:∀η,|G η|≤K:=labEnvGenerator_bound S p hp R L hR hL F C hC
  have hHb:∀η,|H η|≤K2:=labEnvGenerator_bound S p hp R L hR hL F2 (C^2) hF2b
  have hGI:Integrable G μ:=Integrable.of_bound hG.stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun η=>by simpa only [Real.norm_eq_abs] using hGb η)
  have hHI:Integrable H μ:=Integrable.of_bound (labEnvGenerator_measurable S p R L F2 hF2M).stronglyMeasurable.aestronglyMeasurable K2 (Eventually.of_forall fun η=>by simpa only [Real.norm_eq_abs] using hHb η)
  have hFGI:Integrable (fun η=>F η*G η) μ:=hGI.bdd_mul hM.stronglyMeasurable.aestronglyMeasurable ⟨C,fun η=>by simpa only [Real.norm_eq_abs] using hC η⟩
  have hEq:(fun η=>H η-2*(F η*G η))=labArrowSquare S p R L F:=funext (labGenerator_squareIdentity S p R L F)
  have h0:∫η,H η ∂μ=0:=labEnvGenerator_invariant ρ hρ hρ1 S hS p R L hR hL hZ F2 hF2 hF2M (C^2) hF2b
  change (∫η,labArrowSquare S p R L F η ∂μ)=-2*(∫η,F η*G η ∂μ)
  rw [←hEq,integral_sub hHI (hFGI.const_mul 2),integral_const_mul,h0,zero_sub]
  ring
#print axioms labGenerator_squareIdentity
#print axioms labGenerator_energyIdentity
end
end ASEP1D
