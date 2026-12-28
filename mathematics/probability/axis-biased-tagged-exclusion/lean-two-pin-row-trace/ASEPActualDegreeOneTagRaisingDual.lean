import ASEPActualDegreeOneTagRaisePairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneTagRaisingSplit (ρ:ℝ) (j:TaggedShiftKind) (u:JointOrbitSeq) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠2→g B=0) (huE:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤):
    let a:=squeezeSite (actualPalmDirection j)
    let v:=actualOneTupleLine (pinSlice a g) (pinSlice_l2 g a hg)
    actualDegreeOneTagRaisingPair ρ j u g=
    -(Real.sqrt (ρ*(1-ρ)):ℂ)*(inner ℂ v (actualJointShift (actualPalmSiteIndex (actualPalmDirection j)) u-u)+
      ∑' q:Fin 2→ℤ,star (pinSlice a g {(q 0,q 1)})*actualDegreeOneTagDefect j u q):=by
  intro a v
  rw [actualDegreeOneTagRaisingPairExact ρ j u g hcard]
  dsimp only
  congr 1
  let V:=actualOneTupleLine (pinSlice a g) (pinSlice_l2 g a hg)
  let U:=actualJointShift (actualPalmSiteIndex (actualPalmDirection j)) u-u
  let F:=actualDegreeOneTagDefect j u
  have hV:Summable fun q=>‖V q‖^2:=jointSeq_sq_summable _
  have hU:Summable fun q=>‖U q‖^2:=jointSeq_sq_summable _
  have hF:Summable fun q=>‖F q‖^2:=by
    have hfin:(∑' q,ENNReal.ofReal (‖F q‖^2))≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) huE) (actualDegreeOneTagDefectMass j u)
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin
  have hterm (q:Fin 2→ℤ):u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm (q 0,q 1)))-u q=U q+F q:=by
    unfold U F actualDegreeOneTagDefect
    rw [lp.coeFn_sub,Pi.sub_apply,actualJointShift_val]
    ring
  simp_rw [hterm,mul_add]
  change (∑' q,(star (V q)*U q+star (V q)*F q))=inner ℂ V U+∑' q,star (V q)*F q
  rw [(actualCountableComplexPairCauchy U V hU hV).1.tsum_add (actualCountableComplexPairCauchy F V hF hV).1,lp.inner_eq_tsum]
  congr 1
  apply tsum_congr
  intro q
  simp [RCLike.inner_apply,mul_comm]

theorem actualDegreeOneTagRaisingDual (ρ:ℝ) (j:TaggedShiftKind) (u:JointOrbitSeq) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠2→g B=0) (huE:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hgE:complexExchangeEnergy 2 g≠⊤):
    ENNReal.ofReal (‖actualDegreeOneTagRaisingPair ρ j u g‖)≤
      ENNReal.ofReal (Real.sqrt (ρ*(1-ρ)))*
      (((9:ℝ≥0∞)*(∫⁻ z:UnitTorus2,ENNReal.ofReal (scalarTorusSymbol z*actualTransportLogWeight z*‖jointMomentumSpectrum u z‖^2)))^(1/2:ℝ)*
        ((2304000:ℝ≥0∞)*complexExchangeEnergy 2 g)^(1/2:ℝ)+
        (120*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)*complexExchangeEnergy 2 g)^(1/2:ℝ)):=by
  rw [actualDegreeOneTagRaisingSplit ρ j u g hg hcard huE]
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply mul_le_mul_left'
  apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply add_le_add
  · exact actualDegreeOneOrdinaryPinDual j u (squeezeSite (actualPalmDirection j)) g hg hgE
  · have h:=ENNReal.rpow_le_rpow (actualDegreeOneTagDefectPinDual j u (squeezeSite (actualPalmDirection j)) g hg hcard huE hgE) (by norm_num:0≤(1/2:ℝ))
    rw [ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at h
    norm_num at h
    simpa using h

#print axioms actualDegreeOneTagRaisingSplit
#print axioms actualDegreeOneTagRaisingDual
end
end ASEPTwoPin
