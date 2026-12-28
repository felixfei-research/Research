import ASEPActualReferenceFiberSpectrum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualSpectrumNorm_aemeasurable (u:JointOrbitSeq):
    AEMeasurable (fun z:UnitTorus2=>ENNReal.ofReal (‖jointMomentumSpectrum u z‖^2)) volume:=
  ((Lp.memLp (jointMomentumSpectrum u)).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal

theorem actualSpectrumNorm_lintegral (u:JointOrbitSeq):
    (∫⁻ z:UnitTorus2,ENNReal.ofReal (‖jointMomentumSpectrum u z‖^2))=
      ∑' p:Fin 2→ℤ,ENNReal.ofReal (‖u p‖^2):=by
  have hi:Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum u z‖^(2:ℝ≥0∞).toReal) volume:=
    (Lp.memLp (jointMomentumSpectrum u)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hi':Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum u z‖^2) volume:=by simpa using hi
  rw [←ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall (fun _=>sq_nonneg _)),jointSpectrumParseval]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable u)

theorem actualReferenceMarkedIntegral (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (A:JointMarkedBase):
    AEMeasurable (fun z:UnitTorus2=>fullMarkedMass n (actualReferenceFiberOfSpectrum n hn g hg z) A.val) volume ∧
    (∫⁻ z:UnitTorus2,fullMarkedMass n (actualReferenceFiberOfSpectrum n hn g hg z) A.val)=
      ∑' p:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift p A.val):=by
  classical
  by_cases he:neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n
  · let u:=jointMarkedGradientSeq n hn A.val.2 he.2 A.val.1.1 A.val.1.2 g hg
    have ha: (fun z:UnitTorus2=>ENNReal.ofReal (‖jointMomentumSpectrum u z‖^2))=ᵐ[volume]
      (fun z=>fullMarkedMass n (actualReferenceFiberOfSpectrum n hn g hg z) A.val):=by
      filter_upwards [actualReferenceSpectrum_marked n hn g hg A.val.2 he.2 A.val.1.1 A.val.1.2] with z hz
      unfold fullMarkedMass;rw [if_pos he];unfold markedNorm
      rw [hz]
    refine ⟨(actualSpectrumNorm_aemeasurable u).congr ha,?_⟩
    rw [←lintegral_congr_ae ha,actualSpectrumNorm_lintegral]
    apply tsum_congr;intro p
    unfold fullMarkedMass
    rw [if_pos ((fullJointMarkedCondition n A.val p).2 he)]
    unfold markedNorm
    change ENNReal.ofReal (‖u p‖^2)=ENNReal.ofReal (‖g (jointShiftCloud p A.val.2)-g (swapSet (jointShiftSite p A.val.1.1) (jointShiftSite p A.val.1.2) (jointShiftCloud p A.val.2))‖^2)
    rw [jointMarkedGradient_val]
  · have h0:∀ z:UnitTorus2,fullMarkedMass n (actualReferenceFiberOfSpectrum n hn g hg z) A.val=0:=by
      intro z;unfold fullMarkedMass;rw [if_neg he]
    have h1:∀ p:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift p A.val)=0:=by
      intro p;unfold fullMarkedMass;rw [if_neg (fun h=>he ((fullJointMarkedCondition n A.val p).1 h))]
    simp_rw [h0,h1,tsum_zero,lintegral_zero]
    exact ⟨aemeasurable_const,trivial⟩

theorem actualReferenceEnergyDirectIntegral (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    (∫⁻ z:UnitTorus2,actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z))=complexExchangeEnergy n g:=by
  letI:Countable JointMarkedBase:=Function.Injective.countable (f:=fun A:JointMarkedBase=>A.val) Subtype.val_injective
  unfold actualFiberEnergy
  rw [lintegral_tsum (fun A=>(actualReferenceMarkedIntegral n hn g hg A).1)]
  simp_rw [(actualReferenceMarkedIntegral n hn g hg _).2]
  change _=∑' e:MarkedEdge,fullMarkedMass n g e
  rw [actualJointMarkedOrbitTsum]

theorem actualReferenceMassDirectIntegral (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    (∫⁻ z:UnitTorus2,actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z))=homogeneousSqMass n g:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b h=>Subtype.ext (Subtype.ext (Subtype.ext h)))
  unfold actualFiberMass actualReferenceFiberOfSpectrum
  have h:∀ A:JointDegreeRep n,∀ z:UnitTorus2,
      actualCovariantFiber n hn (fun p=>mFourier (-p) z) (fun A=>jointMomentumSpectrum (physicalJointSeq n g hg A) z) A.val.val.val=
      jointMomentumSpectrum (physicalJointSeq n g hg A) z:=by
    intro A z
    exact actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]) A
  simp_rw [h]
  rw [lintegral_tsum (fun A=>actualSpectrumNorm_aemeasurable (physicalJointSeq n g hg A))]
  simp_rw [actualSpectrumNorm_lintegral]
  rw [homogeneousSqMass_joint n hn]
  rfl

#print axioms actualReferenceEnergyDirectIntegral
#print axioms actualReferenceMassDirectIntegral
end
end ASEPTwoPin
