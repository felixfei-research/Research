import ASEPActualRelationExchangeSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

def horizontalStep (a:Site):Site:=(a.1+1,a.2)
def verticalStep (k:ℤ) (a:Site):Site:=(a.1,a.2+k)

theorem horizontalStep_neighbor (a:Site):neighbor a (horizontalStep a):=by
  rcases a with ⟨x,y⟩;unfold neighbor horizontalStep;dsimp
  right;constructor;· rfl
  rw [show x-(x+1)= -1 by ring];norm_num

theorem verticalStep_neighbor (k:ℤ) (hk:|k|=1) (a:Site):neighbor a (verticalStep k a):=by
  rcases a with ⟨x,y⟩;unfold neighbor verticalStep;dsimp
  left;constructor;· rfl
  rw [show y-(y+k)= -k by ring,abs_neg,hk]

theorem verticalStep_injective (k:ℤ):Function.Injective (verticalStep k):=by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  simp [verticalStep] at h
  exact Prod.ext h.1 h.2

def squeezedDiagStep (k:ℤ) (a:Site):Site:=horizontalStep (verticalStep k a)

def squeezedExchangeEnergy (n:ℕ) (f:Finset Site→ℂ):ℝ≥0∞:=actualRelationEnergy squeezedNeighbor n f

theorem actualSqueezedDiagBound (n:ℕ) (f:Finset Site→ℂ) (k:ℤ) (hk:|k|=1):
    (∑'a:Site,if a.2=0∧0≤a.1 then actualBondEnergy n f a (squeezedDiagStep k a) else 0)≤
      9*complexExchangeEnergy n f:=by
  let E:=complexExchangeEnergy n f
  let V:=fun a:Site=>actualBondEnergy n f a (verticalStep k a)
  let H:=fun a:Site=>actualBondEnergy n f a (horizontalStep a)
  have hV:(∑'a,V a)≤E:=by
    unfold E;rw [←actualReferenceRelationEnergy]
    simpa only [if_true] using actualRelationEnergy_selected neighbor (fun _=>True) (verticalStep k) n f (fun a _=>verticalStep_neighbor k hk a)
  have hH:(∑'a,H a)≤E:=by
    unfold E;rw [←actualReferenceRelationEnergy]
    simpa only [if_true] using actualRelationEnergy_selected neighbor (fun _=>True) horizontalStep n f (fun a _=>horizontalStep_neighbor a)
  have hshift:(∑'a:Site,H (verticalStep k a))≤E:=(ENNReal.tsum_comp_le_tsum_of_injective (verticalStep_injective k) H).trans hH
  calc
    _≤∑'a:Site,3*(2*V a+H (verticalStep k a)):=by
      apply ENNReal.tsum_le_tsum
      intro a
      split_ifs
      · exact actualBondEnergy_triangle n f a (verticalStep k a) (squeezedDiagStep k a) (by
          intro he;have hh:=congrArg Prod.snd he;unfold verticalStep at hh;dsimp at hh;have hk0:k≠0:=by intro h;subst k;norm_num at hk
          omega) (by
          intro he;have hh:=congrArg Prod.fst he;unfold squeezedDiagStep horizontalStep verticalStep at hh;dsimp at hh;omega) (by
          intro he;have hh:=congrArg Prod.fst he;unfold squeezedDiagStep horizontalStep verticalStep at hh;dsimp at hh;omega)
      · exact zero_le _
    _=3*(2*(∑'a,V a)+(∑'a:Site,H (verticalStep k a))):=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    _≤3*(2*E+E):=mul_le_mul_left' (add_le_add (mul_le_mul_left' hV _) hshift) _
    _=_:=by ring

theorem actualSqueezedUpperEnergy (n:ℕ) (f:Finset Site→ℂ):
    squeezedExchangeEnergy n f≤40*complexExchangeEnergy n f:=by
  let E:=complexExchangeEnergy n f
  let P:=fun a:Site=>¬(a.2=0∧a.1= -1)
  let Q:=fun a:Site=>¬(0≤a.1∧(a.2= -1∨a.2=0))
  let R:=fun a:Site=>a.2=0∧0≤a.1
  let H:=fun a b:Site=>P a∧b=horizontalStep a
  let V:=fun a b:Site=>Q a∧b=verticalStep 1 a
  let U:=fun a b:Site=>R a∧b=squeezedDiagStep 1 a
  let D:=fun a b:Site=>R a∧b=squeezedDiagStep (-1) a
  have hF:∀a b,squeezedForward a b→((H a b∨V a b)∨U a b)∨D a b:=by
    intro a b h
    unfold squeezedForward at h
    rcases h with h|h|h
    · exact Or.inl (Or.inl (Or.inl ⟨h.2,h.1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h.2,h.1⟩))
    · rcases a with ⟨x,y⟩
      rcases h with ⟨hy,hx,hh|hh⟩
      · dsimp at hy hx hh;subst y;exact Or.inl (Or.inr ⟨⟨rfl,hx⟩,hh⟩)
      · dsimp at hy hx hh;subst y;exact Or.inr ⟨⟨rfl,hx⟩,hh⟩
  have hR:actualRelationEnergy squeezedForward n f≤
      actualRelationEnergy H n f+actualRelationEnergy V n f+actualRelationEnergy U n f+actualRelationEnergy D n f:=by
    apply (actualRelationEnergy_mono _ _ n f hF).trans
    apply (actualRelationEnergy_union (fun a b=>(H a b∨V a b)∨U a b) D n f).trans
    apply add_le_add_right
    apply (actualRelationEnergy_union (fun a b=>H a b∨V a b) U n f).trans
    apply add_le_add_right
    exact actualRelationEnergy_union H V n f
  have hH:actualRelationEnergy H n f≤E:=by
    unfold E;rw [←actualReferenceRelationEnergy]
    exact actualRelationEnergy_mono H neighbor n f (by rintro a b ⟨_,rfl⟩;exact horizontalStep_neighbor a)
  have hV:actualRelationEnergy V n f≤E:=by
    unfold E;rw [←actualReferenceRelationEnergy]
    exact actualRelationEnergy_mono V neighbor n f (by rintro a b ⟨_,rfl⟩;exact verticalStep_neighbor 1 (by norm_num) a)
  have hU:actualRelationEnergy U n f≤9*E:=by
    unfold U R
    rw [actualRelationEnergy_single]
    apply le_trans _ (actualSqueezedDiagBound n f 1 (by norm_num))
    apply ENNReal.tsum_le_tsum;intro a;split_ifs <;> rfl
  have hD:actualRelationEnergy D n f≤9*E:=by
    unfold D R
    rw [actualRelationEnergy_single]
    apply le_trans _ (actualSqueezedDiagBound n f (-1) (by norm_num))
    apply ENNReal.tsum_le_tsum;intro a;split_ifs <;> rfl
  unfold squeezedExchangeEnergy
  apply (actualRelationEnergy_forward squeezedNeighbor squeezedForward n f (fun a b=>(squeezedNeighbor_class a b).1)).trans
  apply (mul_le_mul_left' (hR.trans (add_le_add (add_le_add (add_le_add hH hV) hU) hD)) 2).trans
  ring_nf
  exact le_rfl

#print axioms actualSqueezedUpperEnergy
end
end ASEPTwoPin
