import ASEPActualSqueezeEdgeClass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualBondEnergy (n:ℕ) (f:Finset Site→ℂ) (a b:Site):ℝ≥0∞:=
  ∑' B:Finset Site,if B.card=n then ENNReal.ofReal (‖f B-f (swapSet a b B)‖^2) else 0

theorem actualBondEnergy_symm (n:ℕ) (f:Finset Site→ℂ) (a b:Site):
    actualBondEnergy n f a b=actualBondEnergy n f b a:=by
  unfold actualBondEnergy
  simp_rw [swapSet_symm a b]

theorem actualBondEnergy_reindex (n:ℕ) (f:Finset Site→ℂ) (a b c d:Site):
    (∑'B:Finset Site,if B.card=n then ENNReal.ofReal (‖f (swapSet c d B)-f (swapSet a b (swapSet c d B))‖^2) else 0)=actualBondEnergy n f a b:=by
  let e:Finset Site≃Finset Site:=⟨swapSet c d,swapSet c d,swapSet_inv c d,swapSet_inv c d⟩
  have he:=e.tsum_eq (fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖f B-f (swapSet a b B)‖^2) else 0)
  simpa only [e,Equiv.coe_fn_mk,swapSet_card,actualBondEnergy] using he

theorem actualSwapConjugateCloud (a b c:Site) (hab:a≠b) (hbc:b≠c) (hac:a≠c) (B:Finset Site):
    swapSet a b (swapSet b c (swapSet a b B))=swapSet a c B:=by
  ext z
  simp only [swapSet_mem]
  have he:Equiv.swap a b (Equiv.swap b c (Equiv.swap a b z))=Equiv.swap a c z:=by
    by_cases ha:z=a
    · subst z;simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    · by_cases hb:z=b
      · subst z;rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hab hac,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
      · by_cases hc:z=c
        · subst z;simp [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne,ha,hb,hc]
  rw [he]

theorem actualBondEnergy_triangle (n:ℕ) (f:Finset Site→ℂ) (a b c:Site)
    (hab:a≠b) (hbc:b≠c) (hac:a≠c):
    actualBondEnergy n f a c≤3*(2*actualBondEnergy n f a b+actualBondEnergy n f b c):=by
  let F:=fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖f B-f (swapSet a b B)‖^2) else 0
  let G:=fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖f (swapSet a b B)-f (swapSet b c (swapSet a b B))‖^2) else 0
  let H:=fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖f (swapSet b c (swapSet a b B))-f (swapSet a b (swapSet b c (swapSet a b B)))‖^2) else 0
  calc
    _≤∑'B:Finset Site,3*(F B+G B+H B):=by
      unfold actualBondEnergy
      apply ENNReal.tsum_le_tsum
      intro B
      unfold F G H
      split_ifs with hb
      · rw [←actualSwapConjugateCloud a b c hab hbc hac B]
        let p:=f B-f (swapSet a b B)
        let q:=f (swapSet a b B)-f (swapSet b c (swapSet a b B))
        let r:=f (swapSet b c (swapSet a b B))-f (swapSet a b (swapSet b c (swapSet a b B)))
        have ht:f B-f (swapSet a b (swapSet b c (swapSet a b B)))=p+q+r:=by unfold p q r;ring
        rw [ht,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_add (by positivity) (sq_nonneg _),←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ))]
        apply ENNReal.ofReal_le_ofReal
        have hh:‖p+q+r‖≤‖p‖+‖q‖+‖r‖:=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        have hsq:‖p+q+r‖^2≤(‖p‖+‖q‖+‖r‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hh
        exact hsq.trans (by nlinarith [sq_nonneg (‖p‖-‖q‖),sq_nonneg (‖p‖-‖r‖),sq_nonneg (‖q‖-‖r‖)])
      · simp
    _=3*(2*actualBondEnergy n f a b+actualBondEnergy n f b c):=by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_add]
      have hG:(∑'B,G B)=actualBondEnergy n f b c:=actualBondEnergy_reindex n f b c a b
      have hH:(∑'B,H B)=actualBondEnergy n f a b:=by
        let e:Finset Site≃Finset Site:=⟨swapSet a b,swapSet a b,swapSet_inv a b,swapSet_inv a b⟩
        have he:=e.tsum_eq (fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖f (swapSet b c B)-f (swapSet a b (swapSet b c B))‖^2) else 0)
        have h0:(∑'B,H B)=∑' B:Finset Site,if B.card=n then ENNReal.ofReal (‖f (swapSet b c B)-f (swapSet a b (swapSet b c B))‖^2) else 0:=by
          simpa only [e,Equiv.coe_fn_mk,swapSet_card,H] using he
        rw [h0,actualBondEnergy_reindex]
      rw [hG,hH]
      change 3*(actualBondEnergy n f a b+actualBondEnergy n f b c+actualBondEnergy n f a b)=_
      ring

#print axioms actualBondEnergy_triangle
end
end ASEPTwoPin
