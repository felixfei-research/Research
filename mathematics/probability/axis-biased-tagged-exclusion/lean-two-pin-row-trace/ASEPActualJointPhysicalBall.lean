import ASEPActualTorusBallProjection
open Finset BigOperators ENNReal MeasureTheory Set Filter UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def jointIndexEquiv : (Fin 2→ℤ)≃ℤ×ℤ:=
  ⟨fun p=>(p 0,p 1),fun q=>jointIndex q.1 q.2,by intro p;funext i;fin_cases i <;> rfl,by intro q;rcases q with ⟨m,k⟩;rfl⟩

def jointPhysicalShift (A:JointDegreeRep n) (p:Fin 2→ℤ):Finset Site:=
  verticalShiftCloud (p 1) (horizontalShiftCloud (p 0) A.val.val.val)

theorem jointPhysicalShift_injective (A:JointDegreeRep n):Function.Injective (jointPhysicalShift A):=by
  intro p q he
  have h:((actualJointOrbitEquiv n).symm (A,jointIndexEquiv p)).val.val=
      ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv q)).val.val:=he
  have h1:(actualJointOrbitEquiv n).symm (A,jointIndexEquiv p)=(actualJointOrbitEquiv n).symm (A,jointIndexEquiv q):=
    Subtype.ext (Subtype.ext h)
  exact jointIndexEquiv.injective (congrArg Prod.snd ((actualJointOrbitEquiv n).symm.injective h1))

def physicalJointSeq (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (A:JointDegreeRep n):JointOrbitSeq:=
  ⟨fun p=>g (jointPhysicalShift A p), memℓp_gen (by
      have hs:=hg.comp_injective (jointPhysicalShift_injective A)
      simpa [Function.comp_def] using hs)⟩

def actualPhysicalBallProjection (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (B:Finset Site):ℂ:=by
  classical
  exact if h:B.card=n then
    let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [h];exact hn)⟩,h⟩
    let q:=actualJointOrbitEquiv n C
    actualJointBallProjection δ (physicalJointSeq n g hg q.1) (jointIndex q.2.1 q.2.2)
  else 0

theorem actualPhysicalBallProjection_orbit (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (A:JointDegreeRep n) (p:Fin 2→ℤ):
    actualPhysicalBallProjection n hn δ g hg (jointPhysicalShift A p)=
      actualJointBallProjection δ (physicalJointSeq n g hg A) p:=by
  unfold actualPhysicalBallProjection
  have hc:(jointPhysicalShift A p).card=n:=by unfold jointPhysicalShift;rw [verticalShiftCloud_card,horizontalShiftCloud_card];exact A.val.property
  rw [dif_pos hc]
  change actualJointBallProjection δ (physicalJointSeq n g hg (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv p))).1)
    (jointIndex (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv p))).2.1
      (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv p))).2.2)=_
  rw [Equiv.apply_symm_apply]
  change actualJointBallProjection δ (physicalJointSeq n g hg A) (jointIndexEquiv.symm (jointIndexEquiv p))=_
  rw [Equiv.symm_apply_apply]

theorem actualPhysicalBallProjection_homogeneous (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) (hc:B.card≠n):
    actualPhysicalBallProjection n hn δ g hg B=0:=by unfold actualPhysicalBallProjection;rw [dif_neg hc]

theorem jointSpectrumToOrbit_inverse (u:JointOrbitSeq):jointSpectrumToOrbit (jointMomentumSpectrum u)=u:=by
  simp [jointSpectrumToOrbit,jointMomentumSpectrum]
theorem jointMomentumSpectrum_inverse (v:TorusL2):jointMomentumSpectrum (jointSpectrumToOrbit v)=v:=by
  simp [jointMomentumSpectrum,jointSpectrumToOrbit]

theorem jointSpectrumParseval (u:JointOrbitSeq):
    (∫ z:UnitTorus2,‖jointMomentumSpectrum u z‖^2)=∑' p:Fin 2→ℤ,‖u p‖^2:=by
  rw [←(hasSum_sq_mFourierCoeff (jointMomentumSpectrum u)).tsum_eq]
  apply tsum_congr;intro p
  rw [←mFourierBasis_repr]
  have he:=congrArg (fun u:JointOrbitSeq=>u p) (jointSpectrumToOrbit_inverse u)
  change mFourierBasis.repr (jointMomentumSpectrum u) p=u p at he
  rw [he]

theorem jointBallContraction (δ:ℝ) (u:JointOrbitSeq):
    (∑' p:Fin 2→ℤ,‖actualJointBallProjection δ u p‖^2)≤∑' p:Fin 2→ℤ,‖u p‖^2:=by
  rw [←jointSpectrumParseval (actualJointBallProjection δ u),←jointSpectrumParseval u]
  unfold actualJointBallProjection
  rw [jointMomentumSpectrum_inverse]
  apply integral_mono_ae
  · have hi:Integrable (fun z=>‖ballSpectrum δ (jointMomentumSpectrum u) z‖^(2:ℝ≥0∞).toReal) volume:=
      (Lp.memLp (ballSpectrum δ (jointMomentumSpectrum u))).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using hi
  · have hi:Integrable (fun z=>‖jointMomentumSpectrum u z‖^(2:ℝ≥0∞).toReal) volume:=
      (Lp.memLp (jointMomentumSpectrum u)).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using hi
  · filter_upwards [ballSpectrum_ae δ (jointMomentumSpectrum u)] with z hz
    rw [hz];by_cases hb:z∈actualMomentumBall δ
    · rw [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hb,norm_zero,zero_pow (by decide : 2≠0)]
      exact sq_nonneg _

#print axioms actualPhysicalBallProjection_orbit
#print axioms jointSpectrumParseval
#print axioms jointBallContraction
end
end ASEPTwoPin
