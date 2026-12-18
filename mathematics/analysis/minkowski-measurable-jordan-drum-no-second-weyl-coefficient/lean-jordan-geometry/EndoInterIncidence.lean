import EndoHorizontalIncidence
noncomputable section
namespace EndoJordan
open Set

theorem interGap_lt_next (D : ℝ) (q n : ℕ) : interGap D q n < radius D q (n+1) := by
  unfold interGap
  have hn : -((n+1:ℕ):ℝ)^2 < 0 := neg_lt_zero.mpr (by positivity)
  simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hn) (radius_pos D q (n+1))

theorem interPassage_y_bounds {D : ℝ} (hD : 0<D) (q n : ℕ) {z : Plane}
    (hz : z∈interPassage D q n) : 0<z.2 ∧ z.2<radius D q (n+1) ∧ z.2<radius D q n := by
  have hA := interGap_lt_next D q n
  have hM := radius_antitone hD q (Nat.le_succ n)
  have hmin : min (radius D q n) (radius D q (n+1)) = radius D q (n+1) := min_eq_right hM
  have hz' := hz.2
  simp only [interPassage,rect,mem_prod,mem_Icc] at hz
  rw [hmin] at hz
  refine ⟨by linarith [hz.2.1],by linarith [hz.2.2],by linarith [hz.2.2]⟩

theorem inter_incidence {D : ℝ} (hD : 0<D) (q n m : ℕ) (A : Bool)
    (i : Fin (rows q m)) (j : Fin (2*rows q m)) {z : Plane}
    (hz : z∈room D q m A i.val j.val) (hp : z∈interPassage D q n) :
    i.val=0 ∧ ((m=n ∧ j.val+1=2*rows q m) ∨ (m=n+1 ∧ j.val=0)) := by
  have hpY := interPassage_y_bounds hD q n hp
  have hpX : originX D q n+boxX D q n≤z.1 ∧ z.1≤originX D q (n+1) := by
    refine ⟨hp.1.1,?_⟩
    rw [origin_succ]
    exact hp.1.2
  have hzU := roomRight_le_edge D q m A j.val j.isLt
  have hzL := origin_le_colX D q m A j.val
  have hzX : originX D q m ≤ z.1 ∧ z.1≤originX D q m+boxX D q m :=
    ⟨hzL.trans hz.1.1,hz.1.2.trans hzU⟩
  have nlo : n≤m := by
    by_contra! hn
    have H := (origin_strictMono D q).monotone (Nat.succ_le_of_lt hn)
    rw [origin_succ] at H
    have hg : 0 < interGap D q m := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
    linarith [hpX.1,hzX.2,boxX_pos D q n]
  have nhi : m≤n+1 := by
    by_contra! hn
    have H := (origin_strictMono D q) hn
    linarith [hpX.2,hzX.1]
  have hm : m=n ∨ m=n+1 := by omega
  have hi : i.val=0 := by
    by_contra h
    have hj : (1:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hR := radius_pos D q m
    have hG := gap_pos D q m
    have H := mul_le_mul_of_nonneg_right hj (add_nonneg hR.le hG.le)
    have HY : z.2<radius D q m := by rcases hm with rfl|rfl; exact hpY.2.2; exact hpY.2.1
    have hl := hz.2.1
    unfold rowY at hl
    linarith
  refine ⟨hi,?_⟩
  rcases hm with rfl|rfl
  · left
    refine ⟨rfl,?_⟩
    by_contra h
    have hj : j.val+1 < 2*rows q m := by have := j.isLt; omega
    have H := roomRight_le_edge D q m A (j.val+1) hj
    rw [colX_succ] at H
    have hzR := hz.1.2
    change z.1≤colX D q m A j.val+roomWidth D q m A j.val at hzR
    linarith [hpX.1,hzR,gap_pos D q m,roomWidth_pos D q m A (j.val+1)]
  · right
    refine ⟨rfl,?_⟩
    by_contra h
    have H := colX_mono D q (n+1) A (Nat.one_le_iff_ne_zero.mpr h)
    have H₀ := colX_succ D q (n+1) A 0
    rw [show colX D q (n+1) A 0=originX D q (n+1) by simp [colX]] at H₀
    norm_num only [zero_add] at H₀
    rw [H₀] at H
    have hzR := hz.1.1
    change colX D q (n+1) A j.val≤z.1 at hzR
    linarith [hpX.2,hzR,gap_pos D q (n+1),roomWidth_pos D q (n+1) A 0]

#print axioms inter_incidence
end EndoJordan
