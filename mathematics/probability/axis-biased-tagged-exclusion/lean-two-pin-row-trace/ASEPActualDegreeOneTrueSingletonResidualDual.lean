import ASEPActualDegreeOneTrueSingletonPairIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneTrueResidualConstant (ρ:ℝ) (p:Fin 4→ℝ):ℝ≥0∞:=
  (∑i:Fin 4,ENNReal.ofReal (p i))*(3246:ℝ≥0∞)^(1/2:ℝ)+ENNReal.ofReal (actualDegreeOneUniformResidualConstant ρ p)

theorem actualDegreeOneCompletedDirectionResidualEnnreal (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (u w:JointOrbitSeq) (j:TaggedShiftKind) (R:Finset Site)
    (hR:∀a∉R,u (actualPalmSiteIndex a)=0∧w (actualPalmSiteIndex a)=0):
    ENNReal.ofReal ‖actualDegreeOneCompletedDirectionResidual ρ u w j‖≤
      (3246:ℝ≥0∞)^(1/2:ℝ)*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u))^(1/2:ℝ)*
      (complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w))^(1/2:ℝ):=by
  have hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤:=actualPalmReferenceEnergyFinite 1 (actualDegreeOneCloudLp u)
  have hW:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≠⊤:=actualPalmReferenceEnergyFinite 1 (actualDegreeOneCloudLp w)
  have h:=ENNReal.ofReal_le_ofReal (actualDegreeOneCompletedDirectionResidualDual ρ hρ hρ1 u w j R hR hU hW)
  rw [ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(3246:ℝ)),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal hU,ENNReal.ofReal_toReal hW] at h
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  have hpow (t:ℝ≥0∞): (t^2)^(1/2:ℝ)=t:=by rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
  rwa [hpow,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ))] at hh

theorem actualDegreeOneTrueSingletonResidualFiniteDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u w:JointOrbitSeq) (v:GlobalCloudL2)
    (hv:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp u)) v (Ici 0) 0)
    (R:Finset Site) (hR:∀a∉R,u (actualPalmSiteIndex a)=0∧w (actualPalmSiteIndex a)=0):
    ENNReal.ofReal ‖inner ℂ (actualDegreeOneCloudLp w) (v-actualDegreeOneCloudLp (actualDegreeOneReferenceOperator ρ (actualPalmTaggedVelocity p) u))‖≤
      actualDegreeOneTrueResidualConstant ρ p*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u))^(1/2:ℝ)*
        (complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w))^(1/2:ℝ):=by
  let P:=∑i:Fin 4,ENNReal.ofReal (p i)
  let U:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u))^(1/2:ℝ)
  let W:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w))^(1/2:ℝ)
  let V:=actualDegreeOneCloudLp (orbitWeightedSeqCLM u (actualDegreeOneUniformSpatialSymbol ρ p))
  let L:=actualDegreeOneCloudLp (actualDegreeOneReferenceOperator ρ (actualPalmTaggedVelocity p) u)
  let g:=actualDegreeOneCloudLp w
  have hmain:ENNReal.ofReal ‖inner ℂ g (v-V)‖≤P*(3246:ℝ≥0∞)^(1/2:ℝ)*U*W:=by
    rw [actualDegreeOneTrueUniformDefectPair ρ hρ hρ1 p hp hpos u w v hv R (fun a ha=>(hR a ha).2)]
    apply (ENNReal.ofReal_le_ofReal (norm_sum_le Finset.univ _)).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    rw [show P*(3246:ℝ≥0∞)^(1/2:ℝ)*U*W=P*((3246:ℝ≥0∞)^(1/2:ℝ)*U*W) by ring]
    unfold P
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
    exact mul_le_mul_left' (actualDegreeOneCompletedDirectionResidualEnnreal ρ hρ.le hρ1.le u w _ R hR) _
  have hlin:V-L=actualDegreeOneCloudLp (orbitWeightedSeqCLM u (actualDegreeOneUniformResidualSymbol ρ p)):=by
    unfold V L actualDegreeOneReferenceOperator
    rw [actualDegreeOneUniformSpatialSymbolExact,map_add,←actualDegreeOneCloudLp_sub,add_sub_cancel_right]
  have huni:ENNReal.ofReal ‖inner ℂ g (V-L)‖≤ENNReal.ofReal (actualDegreeOneUniformResidualConstant ρ p)*U*W:=by
    rw [hlin,actualDegreeOneCloudInnerExact]
    exact actualDegreeOneUniformResidualDual ρ p u w
  change ENNReal.ofReal ‖inner ℂ g (v-L)‖≤actualDegreeOneTrueResidualConstant ρ p*U*W
  rw [show v-L=(v-V)+(V-L) by abel,inner_add_right]
  apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact (add_le_add hmain huni).trans_eq (by unfold actualDegreeOneTrueResidualConstant P;ring)

#print axioms actualDegreeOneTrueSingletonResidualFiniteDual
end
end ASEPTwoPin
