import ASEPActualJointMarkedProjection
open Finset BigOperators ENNReal MeasureTheory Set Filter
namespace ASEPTwoPin
noncomputable section

def jointMarkedShift (p:Fin 2→ℤ) (e:MarkedEdge):MarkedEdge :=
  ((jointShiftSite p e.1.1,jointShiftSite p e.1.2),jointShiftCloud p e.2)
theorem jointMarkedShift_add (p q:Fin 2→ℤ) (e:MarkedEdge):
    jointMarkedShift p (jointMarkedShift q e)=jointMarkedShift (q+p) e:=by
  simp [jointMarkedShift,jointShiftSite,verticalShiftSite,horizontalShiftSite,Pi.add_apply,add_assoc,jointShiftCloud_add]
theorem jointMarkedShift_zero (e:MarkedEdge):jointMarkedShift 0 e=e:=by
  simp [jointMarkedShift,jointShiftSite,verticalShiftSite,horizontalShiftSite,jointShiftCloud,horizontalShiftCloud_zero,verticalShiftCloud_zero]

def JointMarkedBase := {e:MarkedEdge//e.1.1=(0,0)}
def jointMarkedOffset (e:MarkedEdge):Fin 2→ℤ:=jointIndex e.1.1.1 e.1.1.2
def jointMarkedBase (e:MarkedEdge):JointMarkedBase:=
  ⟨jointMarkedShift (-jointMarkedOffset e) e,by
    simp [jointMarkedShift,jointShiftSite,verticalShiftSite,horizontalShiftSite,jointMarkedOffset,jointIndex]⟩

def jointMarkedCoords (e:MarkedEdge):JointMarkedBase×(Fin 2→ℤ):=(jointMarkedBase e,jointMarkedOffset e)
def jointMarkedAssemble (q:JointMarkedBase×(Fin 2→ℤ)):MarkedEdge:=jointMarkedShift q.2 q.1.val

theorem jointMarkedAssemble_coords (e:MarkedEdge):jointMarkedAssemble (jointMarkedCoords e)=e:=by
  change jointMarkedShift (jointMarkedOffset e) (jointMarkedShift (-jointMarkedOffset e) e)=e
  rw [jointMarkedShift_add,neg_add_cancel,jointMarkedShift_zero]

theorem jointMarkedCoords_assemble (q:JointMarkedBase×(Fin 2→ℤ)):jointMarkedCoords (jointMarkedAssemble q)=q:=by
  rcases q with ⟨e,p⟩
  have he:jointMarkedOffset (jointMarkedShift p e.val)=p:=by
    funext i;fin_cases i
    · simp [jointMarkedOffset,jointMarkedShift,jointShiftSite,verticalShiftSite,horizontalShiftSite,e.property,jointIndex]
    · simp [jointMarkedOffset,jointMarkedShift,jointShiftSite,verticalShiftSite,horizontalShiftSite,e.property,jointIndex]
  apply Prod.ext
  · apply Subtype.ext
    change jointMarkedShift (-(jointMarkedOffset (jointMarkedShift p e.val))) (jointMarkedShift p e.val)=e.val
    rw [he,jointMarkedShift_add,add_neg_cancel,jointMarkedShift_zero]
  · exact he

def actualJointMarkedOrbitEquiv:MarkedEdge≃JointMarkedBase×(Fin 2→ℤ):=
  ⟨jointMarkedCoords,jointMarkedAssemble,jointMarkedAssemble_coords,jointMarkedCoords_assemble⟩

theorem actualJointMarkedOrbitTsum (f:MarkedEdge→ℝ≥0∞):
    (∑' e,f e)=∑' A:JointMarkedBase,∑' p:Fin 2→ℤ,f (jointMarkedShift p A.val):=by
  trans ∑' q:JointMarkedBase×(Fin 2→ℤ),f (jointMarkedShift q.2 q.1.val)
  · exact (actualJointMarkedOrbitEquiv.symm.tsum_eq f).symm
  · exact ENNReal.tsum_prod (f:=fun (A:JointMarkedBase) (p:Fin 2→ℤ)=>f (jointMarkedShift p A.val))

theorem neighbor_horizontalShift (k:ℤ) (x y:Site):
    neighbor (horizontalShiftSite k x) (horizontalShiftSite k y)↔neighbor x y:=by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  unfold neighbor horizontalShiftSite
  simp only [add_sub_add_right_eq_sub,show (a+k=c+k)↔a=c by omega]

theorem neighbor_jointShift (p:Fin 2→ℤ) (x y:Site):
    neighbor (jointShiftSite p x) (jointShiftSite p y)↔neighbor x y:=by
  unfold jointShiftSite
  rw [neighbor_verticalShift,neighbor_horizontalShift]

theorem fullJointMarkedCondition (n:ℕ) (e:MarkedEdge) (p:Fin 2→ℤ):
    (neighbor (jointMarkedShift p e).1.1 (jointMarkedShift p e).1.2∧(jointMarkedShift p e).2.card=n)↔
      (neighbor e.1.1 e.1.2∧e.2.card=n):=by
  simp only [jointMarkedShift,neighbor_jointShift,jointShiftCloud_card]

theorem actualJointMarkedOrbitContraction (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointMarkedBase):
    (∑' p:Fin 2→ℤ,fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) (jointMarkedShift p A.val))≤
      ∑' p:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift p A.val):=by
  classical
  by_cases he:neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n
  · let u:=jointMarkedGradientSeq n hn A.val.2 he.2 A.val.1.1 A.val.1.2 g hg
    have hfull:∀ p:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift p A.val)=ENNReal.ofReal (‖u p‖^2):=by
      intro p;unfold fullMarkedMass
      rw [if_pos ((fullJointMarkedCondition n A.val p).mpr he)]
      unfold markedNorm
      change ENNReal.ofReal (‖g (jointShiftCloud p A.val.2)-g (swapSet (jointShiftSite p A.val.1.1) (jointShiftSite p A.val.1.2) (jointShiftCloud p A.val.2))‖^2)=_
      rw [jointMarkedGradient_val]
    have hp:∀ p:Fin 2→ℤ,fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) (jointMarkedShift p A.val)=ENNReal.ofReal (‖actualJointBallProjection δ u p‖^2):=by
      intro p;unfold fullMarkedMass
      rw [if_pos ((fullJointMarkedCondition n A.val p).mpr he)]
      unfold markedNorm
      rw [actualBallMarkedGradient]
      rfl
    simp_rw [hfull,hp]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable _),
      ←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable _)]
    exact ENNReal.ofReal_le_ofReal (jointBallContraction δ u)
  · have hz (f:Finset Site→ℂ):∀ p:Fin 2→ℤ,fullMarkedMass n f (jointMarkedShift p A.val)=0:=by
      intro p;unfold fullMarkedMass
      rw [if_neg (fun h=>he ((fullJointMarkedCondition n A.val p).mp h))]
    simp_rw [hz,tsum_zero];exact le_rfl

theorem actualPhysicalBallEnergyContraction (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    complexExchangeEnergy n (actualPhysicalBallProjection n hn δ g hg)≤complexExchangeEnergy n g:=by
  change (∑' e,fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) e)≤∑' e,fullMarkedMass n g e
  rw [actualJointMarkedOrbitTsum,actualJointMarkedOrbitTsum]
  exact ENNReal.tsum_le_tsum (actualJointMarkedOrbitContraction n hn δ g hg)

#print axioms actualJointMarkedOrbitEquiv
#print axioms actualPhysicalBallEnergyContraction
end
end ASEPTwoPin
