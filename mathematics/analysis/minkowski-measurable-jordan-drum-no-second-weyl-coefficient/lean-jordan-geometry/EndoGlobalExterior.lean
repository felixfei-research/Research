import EndoLocalExterior
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

def outerNeighbourhood (D : ℝ) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) : Set Plane :=
  {x | x∉assembledClosed D q A ∧ ∃ y∈assembledClosed D q A, euclidDistance x y<ε}

def totalSpan (D : ℝ) (q : ℕ) : ℝ := ∑' n, (boxX D q n+interGap D q n)
def tallCollar (D : ℝ) (q n : ℕ) (ε : ℝ) : Set Plane :=
  if ε≤boxY D q n then symmetricBoxCollar (originX D q n) 0
     (boxX D q n+interGap D q n) (boxY D q n) ε else ∅

theorem span_term_nonneg (D : ℝ) (q n : ℕ) : 0≤boxX D q n+interGap D q n :=
  add_nonneg (boxX_pos D q n).le (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le

theorem span_nonneg (D : ℝ) (q : ℕ) : 0≤totalSpan D q := tsum_nonneg (span_term_nonneg D q)

theorem block_span_bounded {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (n : ℕ) :
    0≤originX D q n ∧ originX D q n+boxX D q n+interGap D q n≤totalSpan D q := by
  have h : 0≤originX D q n := Finset.sum_nonneg (fun i _ => span_term_nonneg D q i)
  refine ⟨h,?_⟩
  rw [← origin_succ]
  exact (origin_bound_summable hD hD₂ q hq).sum_le_tsum _ (fun i _ => span_term_nonneg D q i)

def baselineBand (D : ℝ) (q : ℕ) (ε : ℝ) : Set Plane :=
  Icc (-1) (totalSpan D q+1) ×ˢ Icc (-ε) (2*ε)

theorem actual_exterior_cover {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) {ε : ℝ} (he : 0<ε) (he₁ : ε≤1) :
    outerNeighbourhood D q A ε ⊆ baselineBand D q ε ∪
      (⋃ n, tallCollar D q n ε) ∪ ⋃ n, localExterior D q n A ε := by
  rintro x ⟨hx,y,hy,hxy⟩
  have Hx := abs_lt.mp ((abs_first_le_distance x y).trans_lt hxy)
  have Hy := abs_lt.mp ((abs_second_le_distance x y).trans_lt hxy)
  rcases hy with ht|ht
  · left; left
    change y=(totalSpan D q,0) at ht
    subst y
    change ((-1≤x.1 ∧ x.1≤totalSpan D q+1) ∧ (-ε≤x.2 ∧ x.2≤2*ε))
    dsimp at Hx Hy
    exact ⟨⟨by linarith [Hx.1,span_nonneg D q],by linarith [Hx.2]⟩,
      ⟨by linarith [Hy.1],by linarith [Hy.2]⟩⟩
  · obtain ⟨n,hy⟩ := mem_iUnion.mp ht
    have hy' : y∈slabBox D q n := assembledBlock_contained D (by linarith) q n (A n) hy
    by_cases H₀ : boxY D q n<ε
    · left; left
      have H := block_span_bounded hD hD₂ q hq n
      simp only [slabBox,rect,mem_prod,mem_Icc,zero_add] at hy'
      change (-1≤x.1 ∧ x.1≤totalSpan D q+1) ∧ (-ε≤x.2 ∧ x.2≤2*ε)
      exact ⟨⟨by linarith [Hx.1,hy'.1.1,H.1],by linarith [Hx.2,hy'.1.2,H.2]⟩,
        ⟨by linarith [Hy.1,hy'.2.1],by linarith [Hy.2,hy'.2.2]⟩⟩
    · by_cases H₁ : x∈slabBox D q n
      · exact Or.inr (mem_iUnion.mpr ⟨n,H₁,hx,y,hy,hxy⟩)
      · left; right
        refine mem_iUnion.mpr ⟨n,?_⟩
        rw [tallCollar,if_pos (le_of_not_gt H₀)]
        exact metric_near_rect_outside_bbox
          (fun h => H₁ (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self h)) hy' hxy

theorem span_perimeter_summable {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) :
    Summable (fun n : ℕ => boxX D q n+interGap D q n+boxY D q n) := by
  apply (origin_bound_summable hD hD₂ q hq).add
  apply ((row_radius_summable hD hD₂ q hq).mul_left 2).of_nonneg_of_le
  · exact fun n => (boxY_pos D q n).le
  · intro n
    have H := mul_le_mul_of_nonneg_left (gap_lt_radius D q n).le (Nat.cast_nonneg (rows q n))
    have G := gap_pos D q n
    unfold boxY
    linarith

def rowPerimSum (D : ℝ) (q : ℕ) : ℝ :=
  ∑' n, (boxX D q n+interGap D q n+boxY D q n)

theorem rowPerimSum_nonneg (D : ℝ) (q : ℕ) : 0≤rowPerimSum D q :=
  tsum_nonneg (fun n => add_nonneg (span_term_nonneg _ _ _) (boxY_pos _ _ _).le)

theorem actual_exterior_volume_bound {D ρ : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (hρ₀ : 0≤ρ) (hρ₁ : ρ<1)
    {ε : ℝ} (he : 0<ε) (he₁ : ε≤1) :
    volume (outerNeighbourhood D q A ε) ≤ ENNReal.ofReal
      (ε*(3*(totalSpan D q+2)+8*rowPerimSum D q) +
        84*ε^ρ*(∑' n, (rows q n:ℝ)^2*radius D q n*(gap D q n)^(1-ρ))) := by
  refine ((measure_mono (actual_exterior_cover hD hD₂ q hq A he he₁)).trans
    ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))).trans ?_
  have bn : volume (baselineBand D q ε) =
      ENNReal.ofReal (ε*(3*(totalSpan D q+2))) := by
    simp only [baselineBand,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (show 0≤totalSpan D q + 1 - (-1) by linarith [span_nonneg D q])]
    congr 1
    ring
  have hTall (n : ℕ) : volume (tallCollar D q n ε) ≤
      ENNReal.ofReal (8*ε*(boxX D q n+interGap D q n+boxY D q n)) := by
    unfold tallCollar
    split_ifs with h
    · refine (boxCollar_bound _ _ _ _ (span_term_nonneg D q n) (boxY_pos D q n).le he.le).trans ?_
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_left h he.le,span_term_nonneg D q n,
        mul_nonneg he.le (span_term_nonneg D q n)]
    · simp
  have htall : volume (⋃ n, tallCollar D q n ε) ≤ ENNReal.ofReal (8*ε*rowPerimSum D q) := by
    apply ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hTall)).trans
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
      (add_nonneg (span_term_nonneg D q n) (boxY_pos D q n).le))
      ((span_perimeter_summable hD hD₂ q hq).mul_left (8*ε)),tsum_mul_left]
    exact le_rfl
  have hl (n : ℕ) : volume (localExterior D q n A ε) ≤
      ENNReal.ofReal (84*ε^ρ*((rows q n:ℝ)^2*radius D q n*(gap D q n)^(1-ρ))) := by
    refine (localExterior_bound (by linarith) q n A he).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have heG := min_interpolates (gap_pos D q n) he hρ₀ hρ₁.le
    calc
      _ ≤ 84*(rows q n:ℝ)^2*radius D q n*((gap D q n)^(1-ρ)*ε^ρ) :=
        mul_le_mul_of_nonneg_left heG (mul_nonneg (by positivity) (radius_pos _ _ _).le)
      _ = _ := by ring
  let a := fun n : ℕ => (rows q n:ℝ)^2*radius D q n*(gap D q n)^(1-ρ)
  have ha : ∀ n, 0≤a n := fun n => mul_nonneg
      (mul_nonneg (sq_nonneg _) (radius_pos _ _ _).le) (Real.rpow_nonneg (gap_pos _ _ _).le _)
  have hloc : volume (⋃ n, localExterior D q n A ε) ≤ ENNReal.ofReal (84*ε^ρ*(∑' n,a n)) := by
    apply ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hl)).trans
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (ha n))
      ((gap_exterior_coefficient_summable (by linarith : 0<D) hρ₁ q).mul_left (84*ε^ρ)),tsum_mul_left]
  refine (add_le_add (add_le_add bn.le htall) hloc).trans ?_
  have h₁ : 0 ≤ ε*(3*(totalSpan D q+2)) := mul_nonneg he.le
    (mul_nonneg (by norm_num) (by linarith [span_nonneg D q]))
  have h₂ : 0 ≤ 8*ε*rowPerimSum D q := mul_nonneg (by positivity) (rowPerimSum_nonneg D q)
  have h₃ : 0 ≤ 84*ε^ρ*(∑' n,a n) := mul_nonneg (by positivity) (tsum_nonneg ha)
  rw [← ENNReal.ofReal_add h₁ h₂,← ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃]
  apply ENNReal.ofReal_le_ofReal
  unfold a
  ring_nf
  exact le_rfl

#print axioms actual_exterior_volume_bound
end EndoJordan
