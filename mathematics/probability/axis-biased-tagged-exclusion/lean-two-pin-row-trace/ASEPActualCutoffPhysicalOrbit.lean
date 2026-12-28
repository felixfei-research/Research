import ASEPActualCutoffTorusStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualBoundedJointMultiplier (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u:JointOrbitSeq):JointOrbitSeq:=
  jointSpectrumToOrbit (actualBoundedTorusMultiplier p hp hb (jointMomentumSpectrum u))

theorem actualBoundedJointMultiplierNorm (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u:JointOrbitSeq):
    ‖actualBoundedJointMultiplier p hp hb u‖≤‖u‖:=by
  have h:‖actualBoundedTorusMultiplier p hp hb (jointMomentumSpectrum u)‖≤‖jointMomentumSpectrum u‖:=by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (jointMomentumSpectrum u)] with z hz
    rw [hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb z).1]
    simpa using mul_le_mul_of_nonneg_right (hb z).2 (norm_nonneg (jointMomentumSpectrum u z))
  unfold actualBoundedJointMultiplier jointSpectrumToOrbit jointMomentumSpectrum at *
  simpa only [LinearIsometryEquiv.norm_map] using h

theorem actualBoundedJointMultiplierStrong (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i)) (hb:∀i z,0≤p i z∧p i z≤1)
    (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1)) (u:JointOrbitSeq):
    Tendsto (fun i=>actualBoundedJointMultiplier (p i) (hp i) (hb i) u) atTop (𝓝 u):=by
  have hh:=actualBoundedTorusMultiplierStrong p hp hb hlim (jointMomentumSpectrum u)
  have hc:Continuous jointSpectrumToOrbit:=mFourierBasis.repr.continuous
  have h:=hc.continuousAt.tendsto.comp hh
  simpa [actualBoundedJointMultiplier,jointSpectrumToOrbit_inverse] using h

def actualPhysicalBoundedMultiplier (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (B:Finset Site):ℂ:=by
  classical
  exact if h:B.card=n then
    let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [h];exact hn)⟩,h⟩
    let q:=actualJointOrbitEquiv n C
    actualBoundedJointMultiplier p hp hb (physicalJointSeq n g hg q.1) (jointIndex q.2.1 q.2.2)
  else 0

theorem actualPhysicalBoundedMultiplier_orbit (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n) (q:Fin 2→ℤ):
    actualPhysicalBoundedMultiplier n hn p hp hb g hg (jointPhysicalShift A q)=
      actualBoundedJointMultiplier p hp hb (physicalJointSeq n g hg A) q:=by
  unfold actualPhysicalBoundedMultiplier
  have hc:(jointPhysicalShift A q).card=n:=by unfold jointPhysicalShift;rw [verticalShiftCloud_card,horizontalShiftCloud_card];exact A.val.property
  rw [dif_pos hc]
  change actualBoundedJointMultiplier p hp hb (physicalJointSeq n g hg (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv q))).1)
    (jointIndex (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv q))).2.1
      (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv q))).2.2)=_
  rw [Equiv.apply_symm_apply]
  change actualBoundedJointMultiplier p hp hb (physicalJointSeq n g hg A) (jointIndexEquiv.symm (jointIndexEquiv q))=_
  rw [Equiv.symm_apply_apply]

theorem actualPhysicalBoundedMultiplier_homogeneous (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) (hc:B.card≠n):
    actualPhysicalBoundedMultiplier n hn p hp hb g hg B=0:=by unfold actualPhysicalBoundedMultiplier;rw [dif_neg hc]

theorem actualJointOrbitNormSquare (u:JointOrbitSeq):
    ‖u‖^2=∑' q:Fin 2→ℤ,‖u q‖^2:=by
  simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u

theorem actualPhysicalBoundedMultiplierMass (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualPhysicalBoundedMultiplier n hn p hp hb g hg)≤homogeneousSqMass n g:=by
  rw [homogeneousSqMass_joint n hn,homogeneousSqMass_joint n hn]
  apply ENNReal.tsum_le_tsum
  intro A
  simp_rw [actualPhysicalBoundedMultiplier_orbit n hn]
  let v:=actualBoundedJointMultiplier p hp hb (physicalJointSeq n g hg A)
  let u:=physicalJointSeq n g hg A
  change (∑'q,ENNReal.ofReal (‖v q‖^2))≤∑'q,ENNReal.ofReal (‖u q‖^2)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable v),
      ←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable u),
      ←actualJointOrbitNormSquare,←actualJointOrbitNormSquare]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (actualBoundedJointMultiplierNorm p hp hb u))

#print axioms actualBoundedJointMultiplierNorm
#print axioms actualBoundedJointMultiplierStrong
#print axioms actualPhysicalBoundedMultiplierMass
end
end ASEPTwoPin
