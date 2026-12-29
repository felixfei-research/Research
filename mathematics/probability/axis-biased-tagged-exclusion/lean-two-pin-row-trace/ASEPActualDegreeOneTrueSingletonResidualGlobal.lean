import ASEPActualDegreeOneWeightedOperatorContinuous
set_option maxHeartbeats 2000000

open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneTrueResidual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u:JointOrbitSeq):GlobalCloudL2:=
  actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos u-
    actualDegreeOneCloudLp (actualDegreeOneReferenceOperator ρ (actualPalmTaggedVelocity p) u)

theorem actualDegreeOneTrueResidualContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):
    Continuous (actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos):=by
  unfold actualDegreeOneTrueResidual actualDegreeOneReferenceOperator
  exact (actualDegreeOneTrueGeneratorContinuous ρ hρ hρ1 p hp hpos).sub
    (actualDegreeOneCloudEmbeddingIsometry.continuous.comp (actualDegreeOneWeightedOperatorContinuous _))

theorem actualDegreeOneTrueResidualSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u w:JointOrbitSeq):
    actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos (u-w)=
      actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos u-actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos w:=by
  unfold actualDegreeOneTrueResidual actualDegreeOneReferenceOperator
  rw [actualDegreeOneTrueGeneratorSub,actualDegreeOneWeightedOperatorSub,actualDegreeOneCloudLp_sub]
  abel

theorem actualDegreeOneTrueResidualConstantFinite (ρ:ℝ) (p:Fin 4→ℝ):
    actualDegreeOneTrueResidualConstant ρ p≠⊤:=by
  unfold actualDegreeOneTrueResidualConstant
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)),ENNReal.ofReal_ne_top⟩

theorem actualDegreeOneTruncationSupport (u:JointOrbitSeq) (S:Finset (Fin 2→ℤ)) (a:Site)
    (ha:a∉S.image jointIndexEquiv):
    (∑q∈S,lp.single 2 q (u q):JointOrbitSeq) (actualPalmSiteIndex a)=0:=by
  rw [lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  rw [lp.single_apply,Pi.single_eq_of_ne]
  intro hh
  apply ha
  exact Finset.mem_image.mpr ⟨q,hq,by rw [←hh];rfl⟩

theorem actualDegreeOneTrueSingletonResidualGlobalDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u w:JointOrbitSeq):
    ENNReal.ofReal ‖inner ℂ (actualDegreeOneCloudLp w) (actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos u)‖≤
      actualDegreeOneTrueResidualConstant ρ p*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u))^(1/2:ℝ)*
        (complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w))^(1/2:ℝ):=by
  let G:=actualDegreeOneTrueResidual ρ hρ hρ1 p hp hpos
  let C:=actualDegreeOneTrueResidualConstant ρ p
  let E:=fun A:JointOrbitSeq=>complexExchangeEnergy 1 (actualDegreeOneCloudLp A)
  let U:=fun S:Finset (Fin 2→ℤ)=>(∑q∈S,lp.single 2 q (u q):JointOrbitSeq)
  let W:=fun S:Finset (Fin 2→ℤ)=>(∑q∈S,lp.single 2 q (w q):JointOrbitSeq)
  have hu:Tendsto U atTop (𝓝 u):=lp.hasSum_single (by norm_num) u
  have hw:Tendsto W atTop (𝓝 w):=lp.hasSum_single (by norm_num) w
  have hg:=actualDegreeOneTrueResidualContinuous ρ hρ hρ1 p hp hpos
  have hw':Tendsto (fun S=>actualDegreeOneCloudLp (W S)) atTop (𝓝 (actualDegreeOneCloudLp w)):=
    (actualDegreeOneCloudEmbeddingIsometry.continuous.tendsto w).comp hw
  have hu':Tendsto (fun S=>G (U S)) atTop (𝓝 (G u)):=(hg.tendsto u).comp hu
  have hinner:Tendsto (fun S=>inner ℂ (actualDegreeOneCloudLp (W S)) (G (U S))) atTop (𝓝 (inner ℂ (actualDegreeOneCloudLp w) (G u))):=hw'.inner hu'
  have hleft:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinner.norm
  have hE:Continuous E:=by
    unfold E
    exact (actualPalmReferenceEnergyContinuous 1).comp (actualDegreeOneCloudEmbeddingIsometry.continuous)
  have hpow:Continuous (fun A:JointOrbitSeq=>(E A)^(1/2:ℝ)):=ENNReal.continuous_rpow_const.comp hE
  have hU: Tendsto (fun S=>C*(E (U S))^(1/2:ℝ)) atTop (𝓝 (C*(E u)^(1/2:ℝ))):=
    (((ENNReal.continuous_const_mul (actualDegreeOneTrueResidualConstantFinite ρ p)).comp hpow).tendsto u).comp hu
  have hW: Tendsto (fun S=>(E (W S))^(1/2:ℝ)) atTop (𝓝 ((E w)^(1/2:ℝ))):=(hpow.tendsto w).comp hw
  have hEf (a:JointOrbitSeq):E a≠⊤:=actualPalmReferenceEnergyFinite 1 (actualDegreeOneCloudLp a)
  have hpowf (a:JointOrbitSeq):(E a)^(1/2:ℝ)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hEf a)
  have hright:=ENNReal.Tendsto.mul hU (Or.inr (hpowf w)) hW (Or.inr (ENNReal.mul_ne_top (actualDegreeOneTrueResidualConstantFinite ρ p) (hpowf u)))
  change ENNReal.ofReal ‖inner ℂ (actualDegreeOneCloudLp w) (G u)‖≤C*(E u)^(1/2:ℝ)*(E w)^(1/2:ℝ)
  apply le_of_tendsto_of_tendsto' hleft hright
  intro S
  let R:=S.image jointIndexEquiv
  have hR:∀a∉R,U S (actualPalmSiteIndex a)=0∧W S (actualPalmSiteIndex a)=0:=by
    intro a ha
    exact ⟨actualDegreeOneTruncationSupport u S a ha,actualDegreeOneTruncationSupport w S a ha⟩
  exact actualDegreeOneTrueSingletonResidualFiniteDual ρ hρ hρ1 p hp hpos (U S) (W S)
    (actualDegreeOneTrueGenerator ρ hρ hρ1 p hp hpos (U S))
    (actualDegreeOneTrueGeneratorSpec ρ hρ hρ1 p hp hpos (U S)).1 R hR

#print axioms actualDegreeOneTrueSingletonResidualGlobalDual
end
end ASEPTwoPin
