import ASEPActualSqueezeLowerRays
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2500000

theorem actualReferenceForwardClass (a b:Site) (h:neighbor a b):
    (b=horizontalStep a∨b=verticalStep 1 a)∨(a=horizontalStep b∨a=verticalStep 1 b):=by
  rcases a with ⟨x,y⟩;rcases b with ⟨z,w⟩
  unfold neighbor horizontalStep verticalStep at *
  dsimp at *
  simp only [Prod.mk.injEq]
  rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [abs_eq (by norm_num:0≤(1:ℤ))] at h' <;> omega

theorem actualSqueezeHorizontalBound (n:ℕ) (f:Finset Site→ℂ):
    (∑'a:Site,actualBondEnergy n f a (horizontalStep a))≤106*squeezedExchangeEnergy n f:=by
  let E:=squeezedExchangeEnergy n f
  let P:=fun a:Site=>¬(a.2=0∧a.1= -1)
  let H:=fun a:Site=>actualBondEnergy n f a (horizontalStep a)
  have hgood:(∑'a:Site,if P a then H a else 0)≤E:=by
    have hh:∀a,P a→squeezedNeighbor a (horizontalStep a):=by
      rintro ⟨x,y⟩ ha;exact (unSqueeze_horizontal x y).2 ha
    apply le_trans _ (actualRelationEnergy_selected squeezedNeighbor P horizontalStep n f hh)
    apply ENNReal.tsum_le_tsum;intro a;split_ifs <;> rfl
  have hbad:(∑'a:Site,if P a then 0 else H a)≤105*E:=by
    have he:(∑'a:Site,if P a then 0 else H a)=H (-1,0):=by
      calc
        _=(∑'a:Site,if a=(-1,0) then H (-1,0) else 0):=by
          apply tsum_congr;rintro ⟨x,y⟩
          unfold P
          simp only [Prod.mk.injEq]
          by_cases h:y=0∧x= -1
          · rcases h with ⟨rfl,rfl⟩;simp
          · simp [h,show ¬(x= -1∧y=0) from fun hh=>h ⟨hh.2,hh.1⟩]
        _=_:=tsum_ite_eq _ _
    rw [he]
    exact actualSqueezedHorizontalGap n f
  calc
    _=(∑'a:Site,if P a then H a else 0)+(∑'a:Site,if P a then 0 else H a):=by
      rw [←ENNReal.tsum_add]
      apply tsum_congr;intro a;change H a=_;split_ifs <;> simp_all
    _≤E+105*E:=add_le_add hgood hbad
    _=_:=by ring

theorem actualSqueezeVerticalBound (n:ℕ) (f:Finset Site→ℂ):
    (∑'a:Site,actualBondEnergy n f a (verticalStep 1 a))≤19*squeezedExchangeEnergy n f:=by
  let E:=squeezedExchangeEnergy n f
  let P:=fun a:Site=>¬(0≤a.1∧(a.2= -1∨a.2=0))
  let U:=fun a:Site=>a.2=0∧0≤a.1
  let L:=fun a:Site=>a.2= -1∧0≤a.1
  let V:=fun a:Site=>actualBondEnergy n f a (verticalStep 1 a)
  have hgood:(∑'a:Site,if P a then V a else 0)≤E:=by
    have hh:∀a,P a→squeezedNeighbor a (verticalStep 1 a):=by
      rintro ⟨x,y⟩ ha;exact (squeezedNeighbor_vertical_up x y).2 ha
    apply le_trans _ (actualRelationEnergy_selected squeezedNeighbor P (verticalStep 1) n f hh)
    apply ENNReal.tsum_le_tsum;intro a;split_ifs <;> rfl
  have hu:(∑'a:Site,if U a then V a else 0)≤9*E:=actualSqueezedRayVertical n f 1 (by norm_num)
  let LRay:=fun a:Site=>if U a then actualBondEnergy n f a (verticalStep (-1) a) else 0
  have hlRay:(∑'a:Site,LRay a)≤9*E:=actualSqueezedRayVertical n f (-1) (by norm_num)
  have hl:(∑'a:Site,if L a then V a else 0)≤9*E:=by
    apply le_trans _ ((ENNReal.tsum_comp_le_tsum_of_injective (verticalStep_injective 1) LRay).trans hlRay)
    apply ENNReal.tsum_le_tsum
    rintro ⟨x,y⟩
    unfold L V LRay U verticalStep
    dsimp
    by_cases ha:y= -1∧0≤x
    · rcases ha with ⟨rfl,hx⟩
      simp [hx,actualBondEnergy_symm n f (x,-1) (x,0)]
    · simp [ha]
  calc
    _≤(∑'a:Site,if P a then V a else 0)+(∑'a:Site,if U a then V a else 0)+(∑'a:Site,if L a then V a else 0):=by
      rw [←ENNReal.tsum_add,←ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro a
      change V a≤_
      by_cases hp:P a
      · simp [hp];exact (le_add_right (le_refl _)).trans (le_add_right (le_refl _))
      · have hh:U a∨L a:=by unfold P U L at *;push_neg at hp;rcases hp.2 with h|h;exact Or.inr ⟨h,hp.1⟩;exact Or.inl ⟨h,hp.1⟩
        rcases hh with h|h <;> simp [hp,h]
    _≤E+9*E+9*E:=add_le_add (add_le_add hgood hu) hl
    _=_:=by ring

theorem actualSqueezedEnergyComparison (n:ℕ) (f:Finset Site→ℂ):
    squeezedExchangeEnergy n f≤40*complexExchangeEnergy n f ∧
      complexExchangeEnergy n f≤250*squeezedExchangeEnergy n f:=by
  refine ⟨actualSqueezedUpperEnergy n f,?_⟩
  let H:=fun a b:Site=>b=horizontalStep a
  let V:=fun a b:Site=>b=verticalStep 1 a
  rw [←actualReferenceRelationEnergy]
  have h:=actualRelationEnergy_forward neighbor (fun a b=>H a b∨V a b) n f actualReferenceForwardClass
  apply h.trans
  apply (mul_le_mul_left' (actualRelationEnergy_union H V n f) 2).trans
  have hH:actualRelationEnergy H n f=(∑'a:Site,actualBondEnergy n f a (horizontalStep a)):=by
    have hh:=actualRelationEnergy_single (fun _=>True) horizontalStep n f
    simpa only [true_and,if_true,H] using hh
  have hV:actualRelationEnergy V n f=(∑'a:Site,actualBondEnergy n f a (verticalStep 1 a)):=by
    have hh:=actualRelationEnergy_single (fun _=>True) (verticalStep 1) n f
    simpa only [true_and,if_true,V] using hh
  rw [hH,hV]
  apply (mul_le_mul_left' (add_le_add (actualSqueezeHorizontalBound n f) (actualSqueezeVerticalBound n f)) 2).trans
  ring_nf;exact le_rfl

#print axioms actualSqueezedEnergyComparison
end
end ASEPTwoPin
