import ASEPActualFiberVerticalEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem jointRep_assemble (n:ℕ) (A:JointDegreeRep n) (p:Fin 2→ℤ):
    jointShiftCloud p A.val.val.val=((actualJointOrbitEquiv n).symm (A,jointIndexEquiv p)).val.val:=rfl

def actualCovariantFiber (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (u:JointDegreeRep n→ℂ) (B:Finset Site):ℂ:=by
  classical
  exact if h:B.card=n then
    let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [h];exact hn)⟩,h⟩
    let q:=actualJointOrbitEquiv n C
    χ (jointIndexEquiv.symm q.2)*u q.1
  else 0

theorem actualCovariantFiber_shift (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (u:JointDegreeRep n→ℂ)
    (A:JointDegreeRep n) (p:Fin 2→ℤ):
    actualCovariantFiber n hn χ u (jointShiftCloud p A.val.val.val)=χ p*u A:=by
  unfold actualCovariantFiber
  rw [dif_pos ((jointShiftCloud_card p A.val.val.val).trans A.val.property)]
  change χ (jointIndexEquiv.symm (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv p))).2)*
    u (actualJointOrbitEquiv n ((actualJointOrbitEquiv n).symm (A,jointIndexEquiv p))).1=_
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem actualCovariantFiber_covariant (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (u:JointDegreeRep n→ℂ)
    (hχ:∀ p q,χ (p+q)=χ p*χ q):
    actualFiberCovariant χ (actualCovariantFiber n hn χ u):=by
  intro k B
  classical
  by_cases h:B.card=n
  · let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [h];exact hn)⟩,h⟩
    let q:=actualJointOrbitEquiv n C
    have he:jointShiftCloud (jointIndexEquiv.symm q.2) q.1.val.val.val=B:=by
      rw [jointRep_assemble,Equiv.apply_symm_apply]
      exact congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
    rw [←he,jointShiftCloud_add,actualCovariantFiber_shift,actualCovariantFiber_shift,hχ]
    ring
  · have h':(jointShiftCloud k B).card≠n:=by rw [jointShiftCloud_card];exact h
    unfold actualCovariantFiber
    rw [dif_neg h',dif_neg h,mul_zero]

theorem jointShiftCloud_zero' (B:Finset Site):jointShiftCloud 0 B=B:=by
  simp [jointShiftCloud,horizontalShiftCloud_zero,verticalShiftCloud_zero]

theorem actualCovariantFiber_rep (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (u:JointDegreeRep n→ℂ)
    (hχ:χ 0=1) (A:JointDegreeRep n):
    actualCovariantFiber n hn χ u A.val.val.val=u A:=by
  have hh:=actualCovariantFiber_shift n hn χ u A 0
  rwa [jointShiftCloud_zero',hχ,one_mul] at hh

theorem actualCovariantFiber_mass (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (u:JointDegreeRep n→ℂ) (hχ:χ 0=1):
    actualFiberMass n (actualCovariantFiber n hn χ u)=∑' A:JointDegreeRep n,ENNReal.ofReal (‖u A‖^2):=by
  unfold actualFiberMass
  simp_rw [actualCovariantFiber_rep n hn χ u hχ]

theorem actualPhysicalVerticalFiberGap (n:ℕ) (hn:0<n) (z:UnitTorus2) (u:JointDegreeRep n→ℂ):
    ENNReal.ofReal (‖mFourier (jointIndex 0 1) z-1‖^2)*(∑' A:JointDegreeRep n,ENNReal.ofReal (‖u A‖^2))≤
      (n:ℝ≥0∞)*actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p z) u):=by
  let χ:=fun p:Fin 2→ℤ=>mFourier p z
  have hχ:χ 0=1:=by simp [χ,mFourier_zero]
  have hcov:=actualCovariantFiber_covariant n hn χ u (fun p q=>mFourier_add)
  have hh:=actualVerticalFiberGap n χ (actualCovariantFiber n hn χ u) hcov (fun p=>mFourier_point_norm p z)
  rw [actualCovariantFiber_mass n hn χ u hχ] at hh
  exact hh

#print axioms actualCovariantFiber_covariant
#print axioms actualPhysicalVerticalFiberGap
end
end ASEPTwoPin
