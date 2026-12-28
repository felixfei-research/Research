import ASEPActualFreePinSlice
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem ball_physicalRadius (δ:ℝ) (z:UnitTorus2) (hz:z∈actualMomentumBall δ):physicalMomentumRadius z≤δ:=by
  obtain ⟨q,hq,rfl⟩:=hz
  have h1:|actualPrincipalCoord (realToUnitTorus q 0)|≤|q.1|:=actualPrincipal_minimal _ _ (by
    change (q.1:MomentumCircle)=unitToMomentum (unitToMomentum.symm (q.1:MomentumCircle))
    rw [Homeomorph.apply_symm_apply])
  have h2:|actualPrincipalCoord (realToUnitTorus q 1)|≤|q.2|:=actualPrincipal_minimal _ _ (by
    change (q.2:MomentumCircle)=unitToMomentum (unitToMomentum.symm (q.2:MomentumCircle))
    rw [Homeomorph.apply_symm_apply])
  have hδ:0≤δ:=by linarith [hq.1.1.1,hq.1.1.2]
  unfold physicalMomentumRadius
  apply (Real.sqrt_le_iff).2 ⟨hδ,?_⟩
  have hs1:actualPrincipalCoord (realToUnitTorus q 0)^2≤q.1^2:=by
    have h:|actualPrincipalCoord (realToUnitTorus q 0)|^2≤|q.1|^2:=(sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h1
    simpa only [sq_abs] using h
  have hs2:actualPrincipalCoord (realToUnitTorus q 1)^2≤q.2^2:=by
    have h:|actualPrincipalCoord (realToUnitTorus q 1)|^2≤|q.2|^2:=(sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h2
    simpa only [sq_abs] using h
  have hh:q.1^2+q.2^2≤δ^2:=hq.2
  linarith [hh]

theorem actualPhysicalBallProjection_support (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n):
    ∀ᵐ z:UnitTorus2 ∂volume,δ<physicalMomentumRadius z→
      jointMomentumSpectrum (physicalJointSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg) A) z=0:=by
  have he:physicalJointSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg) A=
    actualJointBallProjection δ (physicalJointSeq n g hg A):=by
      apply lp.ext;funext p;exact actualPhysicalBallProjection_orbit n hn δ g hg A p
  rw [he]
  unfold actualJointBallProjection
  rw [jointMomentumSpectrum_inverse]
  filter_upwards [ballSpectrum_ae δ (jointMomentumSpectrum (physicalJointSeq n g hg A))] with z hz hδ
  rw [hz,Set.indicator_of_notMem (fun hm=>not_le_of_gt hδ (ball_physicalRadius δ z hm))]

theorem actualPhysicalBallReferenceFiber_support (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    ∀ᵐ z:UnitTorus2 ∂volume,δ<physicalMomentumRadius z→
      ∀ B:Finset Site,actualReferenceFiberOfSpectrum n hn (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg) z B=0:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  filter_upwards [ae_all_iff.mpr (actualPhysicalBallProjection_support n hn δ g hg)] with z hz hδ B
  unfold actualReferenceFiberOfSpectrum actualCovariantFiber
  split_ifs with hB
  · simp [hz _ hδ]
  · rfl

theorem actualFreeOrbitLine (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (a:FreeAxisDirection n) (r:FreeAxisRep a):
    freeAxisOrbitSeq a r (actualFreeTupleSeq n g hg)=actualTupleLineSeq n hn g hg (freeTupleIndexEquiv n r.val):=by
  apply lp.ext;funext p
  change tupleZeroExtension g (freeTupleIndexEquiv n (freeAxisBaseShift a r p))=_
  rw [actualTupleLineSeq_val]
  exact congrArg (tupleZeroExtension g) (freeTupleIndexEquiv_shift r.val p)

def freeOutsideBallWeight (δ:ℝ):C(UnitTorus2,ℂ):=
  ⟨fun z=>↑(max 0 (physicalMomentumRadius z-δ)),Complex.continuous_ofReal.comp (continuous_const.max (physicalMomentumRadius_continuous.sub continuous_const))⟩

theorem actualFreeLowWeightedZero (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖freeOutsideBallWeight δ (freeTotalMomentum z)‖^2*
      ‖freeTupleSpectrum (actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)) z‖^2))=0:=by
  let u:=actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)
  let a:FreeAxisDirection n:=((⟨0,hn⟩,0),false)
  let f:=freeOutsideBallWeight δ
  change (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2))=0
  rw [freeWeightedAxisOrbitIntegral a u f]
  letI:Countable (FreeAxisRep a):=Function.Injective.countable (f:=fun r:FreeAxisRep a=>r.val) Subtype.val_injective
  have h (r:FreeAxisRep a):∀ᵐ z:UnitTorus2 ∂volume,
      ENNReal.ofReal (‖f z‖^2*‖jointMomentumSpectrum (freeAxisOrbitSeq a r u) z‖^2)=0:=by
    unfold u
    rw [actualFreeOrbitLine n hn]
    filter_upwards [actualTupleLineSpectrum n hn (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg) (freeTupleIndexEquiv n r.val),
      actualPhysicalBallReferenceFiber_support n hn δ g hg] with z h1 h2
    by_cases hz:δ<physicalMomentumRadius z
    · rw [h1]
      unfold tupleZeroExtension
      split_ifs
      · rw [h2 hz,zero_div,norm_zero,zero_pow (by decide:2≠0),mul_zero,ENNReal.ofReal_zero]
      · simp
    · have hf:f z=0:=by
        change (↑(max 0 (physicalMomentumRadius z-δ)):ℂ)=0
        rw [max_eq_left (by linarith),Complex.ofReal_zero]
      rw [hf];simp
  apply (lintegral_eq_zero_iff' (AEMeasurable.ennreal_tsum (fun r=>(orbitWeightedNormIntegral _ f).1))).2
  filter_upwards [ae_all_iff.mpr h] with z hz
  simp_rw [hz,tsum_zero]
  rfl

theorem actualFreeLowSupport (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    ∀ᵐ z:FreeTupleTorus n ∂volume,δ<physicalMomentumRadius (freeTotalMomentum z)→
      freeTupleSpectrum (actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)) z=0:=by
  let u:=actualFreeTupleSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)
  let f:=freeOutsideBallWeight δ
  have hm:AEMeasurable (fun z:FreeTupleTorus n=>ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2)) volume:=
    (((f.continuous.comp (freeTotalMomentum_continuous n)).aemeasurable.norm.pow aemeasurable_const).mul
      ((Lp.memLp (freeTupleSpectrum u)).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const)).ennreal_ofReal
  have hz:∀ᵐ z:FreeTupleTorus n ∂volume,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2)=0:=
    (lintegral_eq_zero_iff' hm).1 (actualFreeLowWeightedZero n hn δ g hg)
  filter_upwards [hz] with z hz hδ
  have hp:0<‖f (freeTotalMomentum z)‖^2:=by
    change 0<‖(↑(max 0 (physicalMomentumRadius (freeTotalMomentum z)-δ)):ℂ)‖^2
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,max_eq_right (by linarith)]
    exact sq_pos_of_pos (sub_pos.mpr hδ)
  have hm:(‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2)≤0:=ENNReal.ofReal_eq_zero.mp hz
  change freeTupleSpectrum u z=0
  by_contra hne
  have hpos:0<‖freeTupleSpectrum u z‖:=norm_pos_iff.mpr hne
  exact (not_lt_of_ge hm) (mul_pos hp (sq_pos_of_pos hpos))

#print axioms actualFreeLowSupport
end
end ASEPTwoPin
