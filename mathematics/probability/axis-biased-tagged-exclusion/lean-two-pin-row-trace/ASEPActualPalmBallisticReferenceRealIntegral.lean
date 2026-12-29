import ASEPActualPalmBallisticReferenceInnerIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiberMassInnerRealIntegral (n:ℕ) (hn:0<n) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠n→u B=0):
    (inner ℂ u v).re=∫ z:UnitTorus2,(actualReferenceFiberMassInner n
      (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
      (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z)).re:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  let U:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A)
  let V:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n v (actualReferenceVecL2 v) A)
  let Q:=fun A:JointDegreeRep n=>fun z:UnitTorus2=>star (U A z)*V A z
  have hm (A:JointDegreeRep n):AEStronglyMeasurable (Q A) volume:=
    ((Lp.memLp (U A)).aestronglyMeasurable.star).mul (Lp.memLp (V A)).aestronglyMeasurable
  have hi (A:JointDegreeRep n):Integrable (Q A) volume:=by
    have h:=L2.integrable_inner (𝕜:=ℂ) (U A) (V A)
    exact h.congr (ae_of_all _ fun z=>by change inner ℂ (U A z) (V A z)=_;rw [RCLike.inner_apply];exact mul_comm _ _)
  have hf:(∑'A,∫⁻z,‖Q A z‖ₑ)≠⊤:=actualReferenceFiberMassInnerTermIntegralFinite n hn u v
  have he:(fun z:UnitTorus2=>actualReferenceFiberMassInner n
      (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
      (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z))=fun z=>∑' A,Q A z:=by
    funext z;unfold actualReferenceFiberMassInner actualReferenceFiberOfSpectrum Q U V
    apply tsum_congr;intro A
    rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])]
  have hpoint:∀ᵐ z:UnitTorus2 ∂volume,Summable fun A:JointDegreeRep n=>Q A z:=by
    filter_upwards [actualReferenceSpectrum_finite n hn u,actualReferenceSpectrum_finite n hn v] with z hu hv
    have h:=actualReferenceFiberMassInner_summable n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)
      (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z) hu.1 hv.1
    have heq:(fun A:JointDegreeRep n=>star ((actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z) A.val.val.val)*(actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z) A.val.val.val)=fun A=>Q A z:=by
      funext A;unfold actualReferenceFiberOfSpectrum Q U V
      rw [actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]),actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero])]
    exact heq ▸ h
  have hre:∀ᵐ z:UnitTorus2 ∂volume,(∑' A,Q A z).re=∑' A,(Q A z).re:=by
    filter_upwards [hpoint] with z hz
    exact Complex.reCLM.map_tsum hz
  have hR (A:JointDegreeRep n):AEStronglyMeasurable (fun z=>(Q A z).re) volume:=Complex.continuous_re.comp_aestronglyMeasurable (hm A)
  have hRfin:(∑' A,∫⁻z,‖(Q A z).re‖ₑ)≠⊤:=by
    apply ne_top_of_le_ne_top hf
    apply ENNReal.tsum_le_tsum;intro A
    apply lintegral_mono;intro z
    change ‖(Q A z).re‖ₑ≤‖Q A z‖ₑ
    rw [←ofReal_norm,←ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  have hIntSum:Summable fun A=>∫z:UnitTorus2,Q A z:=by
    have hI (A:JointDegreeRep n):‖∫z:UnitTorus2,Q A z‖≤(∫⁻z:UnitTorus2,‖Q A z‖ₑ).toReal:=by
      rw [←ofReal_integral_norm_eq_lintegral_enorm (hi A),ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
      exact norm_integral_le_integral_norm _
    exact Summable.of_norm ((ENNReal.summable_toReal hf).of_nonneg_of_le (fun _=>norm_nonneg _) hI)
  rw [actualReferenceFiberMassInnerIntegral n hn u v hU,he,integral_tsum hm hf]
  change Complex.reCLM (∑' A, ∫z:UnitTorus2,Q A z)=_
  rw [Complex.reCLM.map_tsum hIntSum]
  have hh:(fun z:UnitTorus2=>(∑' A,Q A z).re)=ᵐ[volume] fun z=>∑' A,(Q A z).re:=hre
  have heR:=congrArg (fun f:UnitTorus2→ℂ=>fun z=>(f z).re) he
  change (fun z=> (actualReferenceFiberMassInner n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z) (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z)).re)=(fun z=>(∑' A,Q A z).re) at heR
  rw [show (∫z:UnitTorus2,(actualReferenceFiberMassInner n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z) (actualReferenceFiberOfSpectrum n hn v (actualReferenceVecL2 v) z)).re)=(∫z:UnitTorus2,(∑' A,Q A z).re) from congrArg (fun f:UnitTorus2→ℝ=>∫z,f z) heR,integral_congr_ae hh,integral_tsum hR hRfin]
  apply tsum_congr;intro A
  exact (Complex.reCLM.integral_comp_comm (hi A)).symm

#print axioms actualReferenceFiberMassInnerRealIntegral
end
end ASEPTwoPin
