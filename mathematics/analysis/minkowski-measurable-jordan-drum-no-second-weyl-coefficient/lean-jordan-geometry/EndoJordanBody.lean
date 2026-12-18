import EndoJordanBlockContainment
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped BigOperators Topology

theorem origin_succ (D : ℝ) (q n : ℕ) :
    originX D q (n+1)=originX D q n+boxX D q n+interGap D q n := by
  unfold originX
  rw [Finset.sum_range_succ]
  ring

theorem boxY_tendsto_zero {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) :
    Tendsto (boxY D q) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => (boxY_pos D q n).le)
    (Eventually.of_forall fun n => ?_) 
    ((row_radius_summable hD hD₂ q hq).mul_left 2 |>.tendsto_atTop_zero)
  unfold boxY
  have h : (1:ℝ)≤rows q n := by
    exact_mod_cast (show 1≤rows q n by unfold rows; exact one_le_pow₀ (by omega))
  have hh := mul_le_mul_of_nonneg_left (gap_lt_radius D q n).le (sub_nonneg.mpr h)
  have H := radius_pos D q n
  linarith

theorem assembled_tails_in_ball {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    ∀ ε>0, ∀ᶠ n in atTop, assembledBlock D q n (A n) ⊆
      ball ((∑' n, (boxX D q n+interGap D q n)),0) ε := by
  intro ε hε
  let x := ∑' n, (boxX D q n+interGap D q n)
  have H := printed_origin_tendsto hD hD₂ q hq
  have H₀ := (Metric.tendsto_atTop.mp H) (ε : ℝ) hε
  have H₁ := (Metric.tendsto_atTop.mp (H.comp (tendsto_add_atTop_nat 1))) ε hε
  have H₂ := (Metric.tendsto_atTop.mp (boxY_tendsto_zero hD hD₂ q hq)) ε hε
  obtain ⟨N₀,h₀⟩ := H₀
  obtain ⟨N₁,h₁⟩ := H₁
  obtain ⟨N₂,h₂⟩ := H₂
  refine eventually_atTop.mpr ⟨max N₀ (max N₁ N₂),?_⟩
  intro n hn z hz
  have w₀ := h₀ n ((le_max_left ..).trans hn)
  have w₁ := h₁ n ((le_max_left ..).trans ((le_max_right ..).trans hn))
  have w₂ := h₂ n ((le_max_right ..).trans ((le_max_right ..).trans hn))
  have B := assembledBlock_contained D (by linarith) q n (A n) hz
  simp only [rect,mem_prod,mem_Icc,zero_add] at B
  have e : originX D q n+(boxX D q n+interGap D q n)=originX D q (n+1) := by
    rw [origin_succ]; ring
  rw [e] at B
  change dist z (x,0) < ε
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_lt,abs_of_nonneg B.2.1]
  change dist (originX D q n) x < ε at w₀
  change dist (originX D q (n+1)) x < ε at w₁
  rw [Real.dist_eq,abs_lt] at w₀ w₁
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (boxY_pos D q n).le] at w₂
  exact ⟨⟨by linarith [w₀.1,B.1.1],by linarith [w₁.2,B.1.2]⟩,B.2.2.trans_lt w₂⟩

theorem actual_assembled_isClosed {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    IsClosed (assembledClosed D q A) :=
  closed_union_with_tail _ _ (fun n => assembledBlock_isClosed _ _ _ _) (assembled_tails_in_ball hD hD₂ q hq A)

#print axioms actual_assembled_isClosed
end EndoJordan
