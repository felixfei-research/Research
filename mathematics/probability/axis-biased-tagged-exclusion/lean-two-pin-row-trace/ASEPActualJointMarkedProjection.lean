import ASEPActualJointMomentumShift
open Finset BigOperators ENNReal MeasureTheory Set Filter
namespace ASEPTwoPin
noncomputable section

def jointShiftSite (p:Fin 2→ℤ) (x:Site):Site:=verticalShiftSite (p 1) (horizontalShiftSite (p 0) x)
def jointShiftCloud (p:Fin 2→ℤ) (B:Finset Site):Finset Site:=verticalShiftCloud (p 1) (horizontalShiftCloud (p 0) B)
theorem jointShiftCloud_card (p:Fin 2→ℤ) (B:Finset Site):(jointShiftCloud p B).card=B.card:=by simp [jointShiftCloud,verticalShiftCloud_card,horizontalShiftCloud_card]
theorem jointShiftCloud_add (p q:Fin 2→ℤ) (B:Finset Site):
    jointShiftCloud p (jointShiftCloud q B)=jointShiftCloud (q+p) B:=by
  unfold jointShiftCloud
  rw [horizontalVerticalCommute,verticalShiftCloud_add,horizontalShiftCloud_add]
  rfl

theorem horizontalShiftCloud_swap (k:ℤ) (x y:Site) (B:Finset Site):
    horizontalShiftCloud k (swapSet x y B)=swapSet (horizontalShiftSite k x) (horizontalShiftSite k y) (horizontalShiftCloud k B):=by
  classical
  unfold horizontalShiftCloud swapSet
  rw [Finset.map_map,Finset.map_map]
  congr 1
  apply Function.Embedding.ext;intro p
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  change horizontalShiftSite k (Equiv.swap x y p) = Equiv.swap (horizontalShiftSite k x) (horizontalShiftSite k y) (horizontalShiftSite k p)
  have hi:Function.Injective (horizontalShiftSite k):=(horizontalShiftEquiv k).injective
  by_cases hx:p=x
  · subst p;simp
  · by_cases hy:p=y
    · subst p;simp
    · have hx':horizontalShiftSite k p≠horizontalShiftSite k x:=fun he=>hx (hi he)
      have hy':horizontalShiftSite k p≠horizontalShiftSite k y:=fun he=>hy (hi he)
      rw [Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne hx' hy']

theorem jointShiftCloud_swap (p:Fin 2→ℤ) (x y:Site) (B:Finset Site):
    jointShiftCloud p (swapSet x y B)=swapSet (jointShiftSite p x) (jointShiftSite p y) (jointShiftCloud p B):=by
  unfold jointShiftCloud jointShiftSite
  rw [horizontalShiftCloud_swap,verticalShiftCloud_swap]

def jointLineSeq (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (g:Finset Site→ℂ)
    (hg:Summable fun C=>‖g C‖^2):JointOrbitSeq:=
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=actualJointOrbitEquiv n C
  actualJointShift (-jointIndex q.2.1 q.2.2) (physicalJointSeq n g hg q.1)

theorem jointLineSeq_val (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (g:Finset Site→ℂ)
    (hg:Summable fun C=>‖g C‖^2) (p:Fin 2→ℤ):
    jointLineSeq n hn B hc g hg p=g (jointShiftCloud p B):=by
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=actualJointOrbitEquiv n C
  have he:jointShiftCloud (jointIndex q.2.1 q.2.2) q.1.val.val.val=B:=by
    have hh:=congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
    exact hh
  change actualJointShift (-jointIndex q.2.1 q.2.2) (physicalJointSeq n g hg q.1) p=_
  rw [actualJointShift_val]
  change g (jointShiftCloud (p- -jointIndex q.2.1 q.2.2) q.1.val.val.val)=_
  rw [←he,jointShiftCloud_add]
  congr 2;abel

theorem actualPhysicalBall_line (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (p:Fin 2→ℤ):
    actualJointBallProjection δ (jointLineSeq n hn B hc g hg) p=
      actualPhysicalBallProjection n hn δ g hg (jointShiftCloud p B):=by
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=actualJointOrbitEquiv n C
  have he:jointShiftCloud (jointIndex q.2.1 q.2.2) q.1.val.val.val=B:=by
    exact congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
  change actualJointBallProjection δ (actualJointShift (-jointIndex q.2.1 q.2.2) (physicalJointSeq n g hg q.1)) p=_
  rw [actualBallProjectionShift,actualJointShift_val]
  rw [←he,jointShiftCloud_add]
  change _=actualPhysicalBallProjection n hn δ g hg (jointPhysicalShift q.1 (jointIndex q.2.1 q.2.2+p))
  rw [actualPhysicalBallProjection_orbit]
  have ha:p- -jointIndex q.2.1 q.2.2=jointIndex q.2.1 q.2.2+p:=by abel
  rw [ha]

def jointMarkedGradientSeq (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (x y:Site)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2):JointOrbitSeq:=
  jointLineSeq n hn B hc g hg-jointLineSeq n hn (swapSet x y B) ((swapSet_card x y B).trans hc) g hg

theorem jointMarkedGradient_val (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (x y:Site)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (p:Fin 2→ℤ):
    jointMarkedGradientSeq n hn B hc x y g hg p=
      g (jointShiftCloud p B)-g (swapSet (jointShiftSite p x) (jointShiftSite p y) (jointShiftCloud p B)):=by
  unfold jointMarkedGradientSeq
  rw [lp.coeFn_sub]
  change jointLineSeq n hn B hc g hg p-jointLineSeq n hn (swapSet x y B) _ g hg p=_
  rw [jointLineSeq_val,jointLineSeq_val,jointShiftCloud_swap]

theorem actualBallMarkedGradient (n:ℕ) (hn:0<n) (B:Finset Site) (hc:B.card=n) (x y:Site) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (p:Fin 2→ℤ):
    actualJointBallProjection δ (jointMarkedGradientSeq n hn B hc x y g hg) p=
      actualPhysicalBallProjection n hn δ g hg (jointShiftCloud p B)-
      actualPhysicalBallProjection n hn δ g hg (swapSet (jointShiftSite p x) (jointShiftSite p y) (jointShiftCloud p B)):=by
  unfold jointMarkedGradientSeq
  rw [actualBallProjectionSub,lp.coeFn_sub]
  change actualJointBallProjection δ (jointLineSeq n hn B hc g hg) p-actualJointBallProjection δ (jointLineSeq n hn (swapSet x y B) _ g hg) p=_
  rw [actualPhysicalBall_line,actualPhysicalBall_line,jointShiftCloud_swap]

#print axioms jointShiftCloud_swap
#print axioms actualBallMarkedGradient
end
end ASEPTwoPin
