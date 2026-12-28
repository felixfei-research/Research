import ASEPActualReferenceDirectIntegral
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualReferenceFiberEnergy_measurable (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    AEMeasurable (fun z:UnitTorus2=>actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z)) volume:=by
  letI:Countable JointMarkedBase:=Function.Injective.countable (f:=fun A:JointMarkedBase=>A.val) Subtype.val_injective
  exact AEMeasurable.ennreal_tsum (fun A=>(actualReferenceMarkedIntegral n hn g hg A).1)

theorem actualReferenceFiberMass_measurable (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    AEMeasurable (fun z:UnitTorus2=>actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)) volume:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b h=>Subtype.ext (Subtype.ext (Subtype.ext h)))
  unfold actualFiberMass actualReferenceFiberOfSpectrum
  have h:∀ A:JointDegreeRep n,∀ z:UnitTorus2,
      actualCovariantFiber n hn (fun p=>mFourier (-p) z) (fun A=>jointMomentumSpectrum (physicalJointSeq n g hg A) z) A.val.val.val=
      jointMomentumSpectrum (physicalJointSeq n g hg A) z:=by
    intro A z;exact actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]) A
  simp_rw [h]
  exact AEMeasurable.ennreal_tsum (fun A=>actualSpectrumNorm_aemeasurable (physicalJointSeq n g hg A))

theorem actualReferenceFiber_ae_finite (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy n g≠⊤):
    ∀ᵐ z:UnitTorus2 ∂volume,
      actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z)≠⊤ ∧
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)≠⊤:=by
  have he:∀ᵐ z:UnitTorus2 ∂volume,actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z)<⊤:=
    ae_lt_top' (actualReferenceFiberEnergy_measurable n hn g hg) (by rw [actualReferenceEnergyDirectIntegral];exact hE)
  have hM:homogeneousSqMass n g≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hm:∀ᵐ z:UnitTorus2 ∂volume,actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)<⊤:=
    ae_lt_top' (actualReferenceFiberMass_measurable n hn g hg) (by rw [actualReferenceMassDirectIntegral];exact hM)
  filter_upwards [he,hm] with z h1 h2
  exact ⟨ne_of_lt h1,ne_of_lt h2⟩

theorem actualReferencePrincipal_nonzero:
    ∀ᵐ z:UnitTorus2 ∂volume,0<(actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2:=by
  have hμ:(volume:Measure UnitTorus2) {z|scalarTorusSymbol z≤0}=0:=by
    apply le_antisymm _ (zero_le _)
    have h:=actualSymbol_sublevel_volume 0 le_rfl (by norm_num)
    simpa using h
  filter_upwards [measure_zero_iff_ae_nmem.mp hμ] with z hz
  by_contra hneg
  have h0:actualPrincipalCoord (z 0)=0:=by nlinarith [sq_nonneg (actualPrincipalCoord (z 0)),sq_nonneg (actualPrincipalCoord (z 1))]
  have h1:actualPrincipalCoord (z 1)=0:=by nlinarith [sq_nonneg (actualPrincipalCoord (z 0)),sq_nonneg (actualPrincipalCoord (z 1))]
  have he:scalarTorusSymbol z=0:=by rw [actualSymbol_principal,h0,h1];norm_num
  exact hz (le_of_eq he)

theorem negativePhysicalCharacter (m:ℤ) (z:UnitAddCircle):
    fourier (-m) z=fourier m (unitToMomentum.symm ((-actualPrincipalCoord z:ℝ):MomentumCircle)):=by
  rw [←unitToMomentum_fourier (-m) z,←unitToMomentum_fourier m (unitToMomentum.symm _),Homeomorph.apply_symm_apply,
    ←actualPrincipalCoord_rep z,fourier_coe_apply,fourier_coe_apply]
  push_cast
  congr 1
  ring

theorem negativeJointPhysicalCharacter (p:Fin 2→ℤ) (z:UnitTorus2):
    mFourier (-p) z=mFourier p (realToUnitTorus (-actualPrincipalCoord (z 0),-actualPrincipalCoord (z 1))):=by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,Fin.prod_univ_two]
  change fourier (-(p 0)) (z 0)*fourier (-(p 1)) (z 1)=_
  rw [negativePhysicalCharacter,negativePhysicalCharacter]
  rfl

def referenceFiberLog (n:ℕ) (z:UnitTorus2):ℝ:=
  Real.log (2+(n:ℝ)/√((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2))

theorem actualReferenceWeightedTupleBound (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy n g≠⊤):
    ∀ᵐ z:UnitTorus2 ∂volume,
      (∑' m:ActualTupleMove n,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m) /
        ENNReal.ofReal (referenceFiberLog n z)≤(36000*(n:ℝ≥0∞))*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z):=by
  filter_upwards [actualReferenceFiber_ae_finite n hn g hg hE,actualReferencePrincipal_nonzero] with z hfin hK
  let K:ℝ×ℝ:=(-actualPrincipalCoord (z 0),-actualPrincipalCoord (z 1))
  let u:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n g hg A) z
  let f:=actualReferenceFiberOfSpectrum n hn g hg z
  have hf:f=actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u:=by
    unfold f actualReferenceFiberOfSpectrum
    simp_rw [negativeJointPhysicalCharacter]
    rfl
  have hK0:|K.1|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hK1:|K.2|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hKn:0<K.1^2+K.2^2:=by dsimp [K];simpa using hK
  have h:=actualPhysicalTupleFiberLog n hn K u hK0 hK1 hKn
    (by rw [←hf];exact hfin.2) (by rw [←hf];exact hfin.1)
  rw [←hf] at h
  have hL:Real.log (2+(n:ℝ)/√(K.1^2+K.2^2))=referenceFiberLog n z:=by
    unfold referenceFiberLog K;simp
  rw [hL] at h
  have hL0:0<referenceFiberLog n z:=by
    unfold referenceFiberLog
    apply Real.log_pos
    have hnon:0≤(n:ℝ)/√((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2):=by positivity
    linarith
  have hLne:ENNReal.ofReal (referenceFiberLog n z)≠0:=ne_of_gt (ENNReal.ofReal_pos.2 hL0)
  apply (ENNReal.div_le_iff hLne ENNReal.ofReal_ne_top).2
  change (∑' m:ActualTupleMove n,actualTupleMoveMass f m)≤_
  rw [ENNReal.ofReal_mul (by positivity:0≤36000*(n:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(36000:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast] at h
  exact h.trans (by ring_nf;exact le_rfl)

#print axioms actualReferenceWeightedTupleBound
end
end ASEPTwoPin
