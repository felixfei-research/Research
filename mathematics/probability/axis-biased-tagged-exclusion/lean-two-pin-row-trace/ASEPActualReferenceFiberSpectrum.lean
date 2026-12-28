import ASEPActualTupleFiberLog
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualReferenceFiberOfSpectrum (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (z:UnitTorus2):Finset Site→ℂ:=
  actualCovariantFiber n hn (fun p=>mFourier (-p) z) (fun A=>jointMomentumSpectrum (physicalJointSeq n g hg A) z)

theorem actualReferenceSpectrum_covariant (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (z:UnitTorus2):
    actualFiberCovariant (fun p=>mFourier (-p) z) (actualReferenceFiberOfSpectrum n hn g hg z):=by
  apply actualCovariantFiber_covariant
  intro p q
  rw [neg_add,mFourier_add]

theorem actualReferenceSpectrum_line (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) (hc:B.card=n):
    (fun z:UnitTorus2=>jointMomentumSpectrum (jointLineSeq n hn B hc g hg) z)=ᵐ[volume]
      (fun z=>actualReferenceFiberOfSpectrum n hn g hg z B):=by
  unfold jointLineSeq
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=actualJointOrbitEquiv n C
  let k:Fin 2→ℤ:=jointIndex q.2.1 q.2.2
  let u:=physicalJointSeq n g hg q.1
  change (fun z:UnitTorus2=>jointMomentumSpectrum (actualJointShift (-k) u) z)=ᵐ[volume] _
  unfold actualJointShift
  rw [jointMomentumSpectrum_inverse]
  filter_upwards [jointSpectralShift_ae (-k) (jointMomentumSpectrum u)] with z hz
  rw [hz]
  unfold actualReferenceFiberOfSpectrum actualCovariantFiber
  rw [dif_pos hc]
  rfl

theorem actualReferenceSpectrum_marked (n:ℕ) (hn:0<n) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) (hc:B.card=n) (x y:Site):
    (fun z:UnitTorus2=>jointMomentumSpectrum (jointMarkedGradientSeq n hn B hc x y g hg) z)=ᵐ[volume]
      (fun z=>actualReferenceFiberOfSpectrum n hn g hg z B-
        actualReferenceFiberOfSpectrum n hn g hg z (swapSet x y B)):=by
  unfold jointMarkedGradientSeq
  change (fun z:UnitTorus2=>mFourierBasis.repr.symm (jointLineSeq n hn B hc g hg-jointLineSeq n hn (swapSet x y B) ((swapSet_card _ _ _).trans hc) g hg) z)=ᵐ[volume] _
  rw [map_sub]
  change (fun z:UnitTorus2=>(jointMomentumSpectrum (jointLineSeq n hn B hc g hg)-jointMomentumSpectrum (jointLineSeq n hn (swapSet x y B) ((swapSet_card _ _ _).trans hc) g hg)) z)=ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (jointMomentumSpectrum (jointLineSeq n hn B hc g hg))
      (jointMomentumSpectrum (jointLineSeq n hn (swapSet x y B) ((swapSet_card _ _ _).trans hc) g hg)),
    actualReferenceSpectrum_line n hn g hg B hc,
    actualReferenceSpectrum_line n hn g hg (swapSet x y B) ((swapSet_card _ _ _).trans hc)] with z h1 h2 h3
  rw [h1,Pi.sub_apply,h2,h3]

#print axioms actualReferenceSpectrum_covariant
#print axioms actualReferenceSpectrum_marked
end
end ASEPTwoPin
