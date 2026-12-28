import ASEPActualCommonPinRadiusPairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualPhysicalHighReferenceFiber_support (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    ∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      ∀ B:Finset Site,actualReferenceFiberOfSpectrum n hn (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg) z B=0:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  filter_upwards [ae_all_iff.mpr (actualPhysicalHighProjection_support n hn δ g hg)] with z hz hδ B
  unfold actualReferenceFiberOfSpectrum actualCovariantFiber
  split_ifs with hB
  · simp [hz _ hδ]
  · rfl

def freeInsideBallWeight (δ:ℝ):C(UnitTorus2,ℂ):=
  ⟨fun z=>↑(max 0 (δ-physicalMomentumRadius z)),Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub physicalMomentumRadius_continuous))⟩

theorem actualFreeHighWeightedZero (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖freeInsideBallWeight δ (freeTotalMomentum z)‖^2*
      ‖freeTupleSpectrum (actualFreeTupleSeq n (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg)) z‖^2))=0:=by
  let u:=actualFreeTupleSeq n (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg)
  let a:FreeAxisDirection n:=((⟨0,hn⟩,0),false)
  let f:=freeInsideBallWeight δ
  change (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2))=0
  rw [freeWeightedAxisOrbitIntegral a u f]
  letI:Countable (FreeAxisRep a):=Function.Injective.countable (f:=fun r:FreeAxisRep a=>r.val) Subtype.val_injective
  have h (r:FreeAxisRep a):∀ᵐ z:UnitTorus2 ∂volume,
      ENNReal.ofReal (‖f z‖^2*‖jointMomentumSpectrum (freeAxisOrbitSeq a r u) z‖^2)=0:=by
    unfold u
    rw [actualFreeOrbitLine n hn]
    filter_upwards [actualTupleLineSpectrum n hn (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg) (freeTupleIndexEquiv n r.val),
      actualPhysicalHighReferenceFiber_support n hn δ g hg] with z h1 h2
    by_cases hz:physicalMomentumRadius z<δ
    · rw [h1]
      unfold tupleZeroExtension
      split_ifs
      · rw [h2 hz,zero_div,norm_zero,zero_pow (by decide:2≠0),mul_zero,ENNReal.ofReal_zero]
      · simp
    · have hf:f z=0:=by
        change (↑(max 0 (δ-physicalMomentumRadius z)):ℂ)=0
        rw [max_eq_left (by linarith),Complex.ofReal_zero]
      rw [hf];simp
  apply (lintegral_eq_zero_iff' (AEMeasurable.ennreal_tsum (fun r=>(orbitWeightedNormIntegral _ f).1))).2
  filter_upwards [ae_all_iff.mpr h] with z hz
  simp_rw [hz,tsum_zero]
  rfl

theorem actualFreeHighSupport (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    ∀ᵐ z:FreeTupleTorus n ∂volume,physicalMomentumRadius (freeTotalMomentum z)<δ→
      freeTupleSpectrum (actualFreeTupleSeq n (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg)) z=0:=by
  let u:=actualFreeTupleSeq n (actualPhysicalHighProjection n hn δ g hg) (actualPhysicalHighProjectionL2 n hn δ g hg)
  let f:=freeInsideBallWeight δ
  have hm:AEMeasurable (fun z:FreeTupleTorus n=>ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2)) volume:=
    (((f.continuous.comp (freeTotalMomentum_continuous n)).aemeasurable.norm.pow aemeasurable_const).mul
      ((Lp.memLp (freeTupleSpectrum u)).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const)).ennreal_ofReal
  have hz:∀ᵐ z:FreeTupleTorus n ∂volume,ENNReal.ofReal (‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2)=0:=
    (lintegral_eq_zero_iff' hm).1 (actualFreeHighWeightedZero n hn δ g hg)
  filter_upwards [hz] with z hz hδ
  have hp:0<‖f (freeTotalMomentum z)‖^2:=by
    change 0<‖(↑(max 0 (δ-physicalMomentumRadius (freeTotalMomentum z))):ℂ)‖^2
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,max_eq_right (by linarith)]
    exact sq_pos_of_pos (sub_pos.mpr hδ)
  have hm:(‖f (freeTotalMomentum z)‖^2*‖freeTupleSpectrum u z‖^2)≤0:=ENNReal.ofReal_eq_zero.mp hz
  change freeTupleSpectrum u z=0
  by_contra hne
  have hpos:0<‖freeTupleSpectrum u z‖:=norm_pos_iff.mpr hne
  exact (not_lt_of_ge hm) (mul_pos hp (sq_pos_of_pos hpos))

#print axioms actualFreeHighSupport
end
end ASEPTwoPin
