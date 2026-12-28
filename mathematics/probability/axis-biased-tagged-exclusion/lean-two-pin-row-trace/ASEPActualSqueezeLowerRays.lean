import ASEPActualSqueezeUpperEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1800000

theorem actualSqueezedSingleBond (n:ℕ) (f:Finset Site→ℂ) (a b:Site) (h:squeezedNeighbor a b):
    actualBondEnergy n f a b≤squeezedExchangeEnergy n f:=by
  unfold squeezedExchangeEnergy actualRelationEnergy
  have hh:=ENNReal.le_tsum (f:=fun p:Site×Site=>if squeezedNeighbor p.1 p.2 then actualBondEnergy n f p.1 p.2 else 0) (a,b)
  simpa [h] using hh

theorem actualSqueezedHorizontalGap (n:ℕ) (f:Finset Site→ℂ):
    actualBondEnergy n f (-1,0) (0,0)≤105*squeezedExchangeEnergy n f:=by
  let E:=squeezedExchangeEnergy n f
  let a:Site:=(-1,0)
  let b:Site:=(-1,1)
  let c:Site:=(0,1)
  let d:Site:=(1,1)
  let e:Site:=(0,0)
  have hab:actualBondEnergy n f a b≤E:=actualSqueezedSingleBond n f a b (by norm_num [a,b,c,d,e,squeezedNeighbor,unSqueezeSite,neighbor])
  have hbc:actualBondEnergy n f b c≤E:=actualSqueezedSingleBond n f b c (by norm_num [a,b,c,d,e,squeezedNeighbor,unSqueezeSite,neighbor])
  have hcd:actualBondEnergy n f c d≤E:=actualSqueezedSingleBond n f c d (by norm_num [a,b,c,d,e,squeezedNeighbor,unSqueezeSite,neighbor])
  have hde:actualBondEnergy n f d e≤E:=actualSqueezedSingleBond n f d e (by norm_num [a,b,c,d,e,squeezedNeighbor,unSqueezeSite,neighbor])
  have hce:actualBondEnergy n f c e≤9*E:=by
    apply (actualBondEnergy_triangle n f c d e (by decide) (by decide) (by decide)).trans
    apply (mul_le_mul_left' (add_le_add (mul_le_mul_left' hcd _) hde) 3).trans
    ring_nf;exact le_rfl
  have hbe:actualBondEnergy n f b e≤33*E:=by
    apply (actualBondEnergy_triangle n f b c e (by decide) (by decide) (by decide)).trans
    apply (mul_le_mul_left' (add_le_add (mul_le_mul_left' hbc _) hce) 3).trans
    ring_nf;exact le_rfl
  apply (actualBondEnergy_triangle n f a b e (by decide) (by decide) (by decide)).trans
  apply (mul_le_mul_left' (add_le_add (mul_le_mul_left' hab _) hbe) 3).trans
  ring_nf;exact le_rfl

theorem actualSqueezedDiagNeighbor (k:ℤ) (hk:|k|=1) (a:Site) (ha:a.2=0∧0≤a.1):
    squeezedNeighbor a (squeezedDiagStep k a):=by
  rcases a with ⟨x,y⟩
  rcases ha with ⟨hy,hx⟩
  dsimp at hy hx;subst y
  rw [abs_eq (by norm_num:0≤(1:ℤ))] at hk
  rcases hk with rfl|rfl
  · exact squeezedNeighbor_diagonal_up x hx
  · exact squeezedNeighbor_diagonal_down x hx

theorem actualSqueezedRayVertical (n:ℕ) (f:Finset Site→ℂ) (k:ℤ) (hk:|k|=1):
    (∑'a:Site,if a.2=0∧0≤a.1 then actualBondEnergy n f a (verticalStep k a) else 0)≤
      9*squeezedExchangeEnergy n f:=by
  let E:=squeezedExchangeEnergy n f
  let P:=fun a:Site=>a.2=0∧0≤a.1
  let Q:=fun a:Site=>a.2=k∧0≤a.1
  let V:=fun a:Site=>if P a then actualBondEnergy n f a (squeezedDiagStep k a) else 0
  let H:=fun a:Site=>if Q a then actualBondEnergy n f a (horizontalStep a) else 0
  have hV:(∑'a,V a)≤E:=by
    unfold V E squeezedExchangeEnergy
    apply le_trans _ (actualRelationEnergy_selected squeezedNeighbor P (squeezedDiagStep k) n f (actualSqueezedDiagNeighbor k hk))
    apply ENNReal.tsum_le_tsum;intro a;split_ifs <;> rfl
  have hk0:k≠0:=by intro hh;subst k;norm_num at hk
  have hH:(∑'a,H a)≤E:=by
    unfold H E squeezedExchangeEnergy
    have hh:∀a,Q a→squeezedNeighbor a (horizontalStep a):=by
      rintro ⟨x,y⟩ ⟨hy,hx⟩
      dsimp at hy hx
      exact (unSqueeze_horizontal x y).2 (by intro h;exact hk0 (hy.symm.trans h.1))
    apply le_trans _ (actualRelationEnergy_selected squeezedNeighbor Q horizontalStep n f hh)
    apply ENNReal.tsum_le_tsum;intro a;split_ifs <;> rfl
  have hshift:(∑'a:Site,H (verticalStep k a))≤E:=(ENNReal.tsum_comp_le_tsum_of_injective (verticalStep_injective k) H).trans hH
  calc
    _≤∑'a:Site,3*(2*V a+H (verticalStep k a)):=by
      apply ENNReal.tsum_le_tsum
      intro a
      by_cases ha:a.2=0∧0≤a.1
      · have hp:P a:=ha
        have hq:Q (verticalStep k a):=by unfold Q verticalStep;dsimp;rw [ha.1,zero_add];exact ⟨rfl,ha.2⟩
        simp only [ha,if_true,V,H,hp,hq]
        rw [actualBondEnergy_symm n f (verticalStep k a) (horizontalStep (verticalStep k a))]
        exact actualBondEnergy_triangle n f a (squeezedDiagStep k a) (verticalStep k a) (by
          intro he;have hh:=congrArg Prod.fst he;unfold squeezedDiagStep horizontalStep verticalStep at hh;dsimp at hh;omega) (by
          intro he;have hh:=congrArg Prod.fst he;unfold squeezedDiagStep horizontalStep verticalStep at hh;dsimp at hh;omega) (by
          intro he;have hh:=congrArg Prod.snd he;unfold verticalStep at hh;dsimp at hh;omega)
      · simp [ha]
    _=3*(2*(∑'a,V a)+(∑'a:Site,H (verticalStep k a))):=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    _≤3*(2*E+E):=mul_le_mul_left' (add_le_add (mul_le_mul_left' hV _) hshift) _
    _=_:=by ring

#print axioms actualSqueezedHorizontalGap
#print axioms actualSqueezedRayVertical
end
end ASEPTwoPin
