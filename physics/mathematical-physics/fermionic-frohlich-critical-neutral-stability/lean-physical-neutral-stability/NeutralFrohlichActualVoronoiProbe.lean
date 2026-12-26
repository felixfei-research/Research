import NeutralFrohlichActualVoronoiCap

/-! Actual nearest-anchor geometry and the cap's integration into the
conditional spin estimate. The analytic one-center Hardy cutoff and
kinetic Lieb–Thirring input remain explicit, while the Voronoi cap
moment is now a theorem on physical ℝ³. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT

theorem actual_voronoi_cover {n : ℕ} [Nonempty (Fin n)] (a : Fin n → PhysSpace)
    (x : PhysSpace) : ∃ i, x ∈ actualVoronoi a i := by
  classical
  obtain ⟨i,hi,hiLe⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun j => dist x (a j)) Finset.univ_nonempty
  let ss : Finset (Fin n) := Finset.univ.filter (fun j => dist x (a j) = dist x (a i))
  have hne : ss.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let k := ss.min' hne
  have hk : dist x (a k) = dist x (a i) :=
    (Finset.mem_filter.mp (Finset.min'_mem ss hne)).2
  refine ⟨k,?_,?_⟩
  · intro j
    rw [hk]
    exact hiLe j (Finset.mem_univ _)
  · intro j hj
    have hle : dist x (a k) ≤ dist x (a j) := by
      rw [hk]
      exact hiLe j (Finset.mem_univ _)
    apply lt_of_le_of_ne hle
    intro hEq
    have hjmem : j ∈ ss := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq.symm.trans hk⟩
    exact (not_le_of_gt hj) (Finset.min'_le ss j hjmem)

theorem nearest_anchor_ball_inside_cell {n : ℕ} [Nontrivial (Fin n)] (a : Fin n → PhysSpace)
    (ha : Function.Injective a) (i : Fin n) :
    Metric.ball (a i) (nearestSeparation a i/4) ⊆ actualVoronoi a i := by
  intro x hx
  have hnear := nearestSeparation_pos a ha i
  have hxd : dist x (a i) < nearestSeparation a i/4 := hx
  have hStrict (j : Fin n) (hj : j≠i) : dist x (a i) < dist x (a j) := by
    have hmin : nearestSeparation a i ≤ dist (a i) (a j) := by
      unfold nearestSeparation
      exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    have htri := dist_triangle (a i) x (a j)
    rw [dist_comm (a i) x] at htri
    linarith
  refine ⟨?_,?_⟩
  · intro j
    by_cases hj : j=i
    · simp [hj]
    · exact (hStrict j hj).le
  · intro j hj
    exact hStrict j (ne_of_lt hj)

theorem actual_voronoi_weight_at_cell {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (i : Fin n) (x : PhysSpace) (hi : x∈actualVoronoi a i) :
    actualVoronoiWeight a s x = capWeight (s i) (a i) x := by
  unfold actualVoronoiWeight
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · intro j hj hji
    exact indicator_of_notMem (fun hjm => Set.disjoint_left.mp (actual_voronoi_disjoint a hji) hjm hi) _
  · intro hi'
    exact False.elim (hi' (Finset.mem_univ _))

/-- Outside the half ball of a nearest anchor, the actual Coulomb-square
weight is bounded by four times the saturated cap in that cell. -/
theorem inverse_square_outside_half_ball {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (i : Fin n) (x : PhysSpace) (hi : x∈actualVoronoi a i) (hs : 0 < s i)
    (hx : s i/2 ≤ dist x (a i)) :
    (dist x (a i))⁻¹^2 ≤ 4*actualVoronoiWeight a s x := by
  rw [actual_voronoi_weight_at_cell a s i x hi]
  unfold capWeight
  rw [← dist_eq_norm]
  have hDist : 0 < dist x (a i) := (div_pos hs (by norm_num)).trans_le hx
  have hMax : max (s i) (dist x (a i)) ≤ 2*dist x (a i) :=
    max_le (by linarith) (by linarith)
  have h1 := one_div_le_one_div_of_le
    (show 0 < max (s i) (dist x (a i)) from hs.trans_le (le_max_left _ _)) hMax
  have h2 : (dist x (a i))⁻¹ ≤ 2*(max (s i) (dist x (a i)))⁻¹ := by
    rw [one_div, one_div, mul_inv_rev] at h1
    linarith
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr hDist.le) h2 2
  nlinarith only [h3]

def physicalCapConstant : ℝ := 16*unitCapIntegral

theorem physicalCapConstant_nonneg : 0 ≤ physicalCapConstant :=
  mul_nonneg (by norm_num) unit_cap_integral_nonneg

/-- The conditional normalized spin probe estimate with the cap
hypothesis removed. The actual cap is the paper's capped inverse-square
field in the deterministic Voronoi cells, differing from the min
formula only at a point of zero distance. -/
theorem actual_conditional_probe_from_voronoi_and_LT {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (ρ : PhysSpace → ℝ)
    (K q C b T near : ℝ) (hK : 0 < K) (hq : 0 < q) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hρ : ∀ x, 0 ≤ ρ x)
    (hIρ : Integrable (fun x => ρ x^(5/3:ℝ)) volume)
    (hIMix : Integrable (fun x => actualVoronoiWeight a (fun i => nearestSeparation a i/4) x*ρ x) volume)
    (hCutoff : (1/2:ℝ)*T-C*b*(∫ x,actualVoronoiWeight a
      (fun i => nearestSeparation a i/4) x*ρ x) ≤ T-b*near)
    (hLT : (K/q^(2/3:ℝ))*(∫ x,ρ x^(5/3:ℝ)) ≤ T) :
    b*near-(conditionalCapConstant K C*physicalCapConstant)*q*b^(5/2:ℝ)*
      (∑ i,(nearestSeparation a i)⁻¹^2) ≤ T := by
  let e := nearestSeparation a
  let W := actualVoronoiWeight a (fun i => e i/4)
  have he : ∀ i, 0 < e i := nearestSeparation_pos a ha
  have hW : ∀ x, 0 ≤ W x := voronoi_weight_nonneg a _
  have hIW := (actual_voronoi_cap_moment_bound a (fun i => e i/4)
    (fun i => div_pos (he i) (by norm_num))).1
  have hCap := actual_voronoi_nearest_scale_cap_moment a e he
  exact conditional_probe_bound_from_spin_lt_and_voronoi_cap volume ρ W K q C
    physicalCapConstant b T near (∑ i,(e i)⁻¹^2) hK hq hC physicalCapConstant_nonneg hb
    hρ hW hIρ hIW hIMix hCutoff hLT hCap

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_voronoi_cover
#print axioms NeutralFrohlichGram.nearest_anchor_ball_inside_cell
#print axioms NeutralFrohlichGram.actual_voronoi_weight_at_cell
#print axioms NeutralFrohlichGram.inverse_square_outside_half_ball
#print axioms NeutralFrohlichGram.physicalCapConstant_nonneg
#print axioms NeutralFrohlichGram.actual_conditional_probe_from_voronoi_and_LT

