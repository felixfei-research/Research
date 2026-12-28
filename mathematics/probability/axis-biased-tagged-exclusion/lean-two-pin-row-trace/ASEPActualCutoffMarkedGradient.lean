import ASEPActualVacancyFullCommutatorStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBoundedTorusMultiplier_shift (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (k:Fin 2→ℤ) (v:TorusL2):
    actualBoundedTorusMultiplier p hp hb (jointSpectralShift k v)=jointSpectralShift k (actualBoundedTorusMultiplier p hp hb v):=by
  apply Lp.ext
  filter_upwards [actualBoundedTorusMultiplier_ae p hp hb (jointSpectralShift k v),
    jointSpectralShift_ae k (actualBoundedTorusMultiplier p hp hb v),
    actualBoundedTorusMultiplier_ae p hp hb v,jointSpectralShift_ae k v] with z ha hh hc hd
  rw [ha,hh,hc,hd]
  ring

theorem actualBoundedJointMultiplier_shift (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (k:Fin 2→ℤ) (u:JointOrbitSeq):
    actualBoundedJointMultiplier p hp hb (actualJointShift k u)=actualJointShift k (actualBoundedJointMultiplier p hp hb u):=by
  unfold actualBoundedJointMultiplier actualJointShift
  rw [jointMomentumSpectrum_inverse,jointMomentumSpectrum_inverse,actualBoundedTorusMultiplier_shift]

theorem actualPhysicalBoundedMultiplier_line (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n)
    (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (k:Fin 2→ℤ):
    actualBoundedJointMultiplier p hp hb (jointLineSeq n hn B hc g hg) k=
      actualPhysicalBoundedMultiplier n hn p hp hb g hg (jointShiftCloud k B):=by
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=actualJointOrbitEquiv n C
  have he:jointShiftCloud (jointIndex q.2.1 q.2.2) q.1.val.val.val=B:=by
    exact congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
  change actualBoundedJointMultiplier p hp hb (actualJointShift (-jointIndex q.2.1 q.2.2) (physicalJointSeq n g hg q.1)) k=_
  rw [actualBoundedJointMultiplier_shift,actualJointShift_val]
  rw [←he,jointShiftCloud_add]
  change _=actualPhysicalBoundedMultiplier n hn p hp hb g hg (jointPhysicalShift q.1 (jointIndex q.2.1 q.2.2+k))
  rw [actualPhysicalBoundedMultiplier_orbit]
  have ha:k- -jointIndex q.2.1 q.2.2=jointIndex q.2.1 q.2.2+k:=by abel
  rw [ha]

theorem actualBoundedMarkedGradient (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (x y:Site)
    (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (k:Fin 2→ℤ):
    actualBoundedJointMultiplier p hp hb (jointMarkedGradientSeq n hn B hc x y g hg) k=
      actualPhysicalBoundedMultiplier n hn p hp hb g hg (jointShiftCloud k B)-
      actualPhysicalBoundedMultiplier n hn p hp hb g hg (swapSet (jointShiftSite k x) (jointShiftSite k y) (jointShiftCloud k B)):=by
  unfold jointMarkedGradientSeq
  rw [actualBoundedJointMultiplier_sub,lp.coeFn_sub]
  change actualBoundedJointMultiplier p hp hb (jointLineSeq n hn B hc g hg) k-
    actualBoundedJointMultiplier p hp hb (jointLineSeq n hn (swapSet x y B) _ g hg) k=_
  rw [actualPhysicalBoundedMultiplier_line,actualPhysicalBoundedMultiplier_line,jointShiftCloud_swap]

#print axioms actualBoundedJointMultiplier_shift
#print axioms actualBoundedMarkedGradient
end
end ASEPTwoPin
