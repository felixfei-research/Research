import SteklovDiameterTrim
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Uniform usable-cell bounds for the two actual normalized
convex-body boundary graphs. No derivative chosen at corners:
monotonicity of successive secants bounds all middle-cell
secants, and the total variation budget bounds the number of
cells whose window is too wide for a small rotated shear.
-/
noncomputable section
open Set Finset
open scoped BigOperators NNReal
namespace SharpSteklov

def collarSecant (f : ℝ → ℝ) (x y : ℝ) : ℝ := (f y-f x)/(y-x)

private theorem collar_secant_le_of_ordered_intervals {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ConcaveOn ℝ S f) {a b x y : ℝ} (ha : a ∈ S) (hy : y ∈ S)
    (hab : a < b) (hbx : b ≤ x) (hxy : x < y) :
    collarSecant f x y ≤ collarSecant f a b := by
  rcases hbx.eq_or_lt with h | h
  · subst x
    exact hf.slope_anti_adjacent ha hy hab hxy
  · have hx : x ∈ S := hf.1.ordConnected.out ha hy ⟨(hab.trans h).le,hxy.le⟩
    exact (hf.slope_anti_adjacent (show b ∈ S from
      hf.1.ordConnected.out ha hy ⟨hab.le,(h.trans hxy).le⟩) hy h hxy).trans
      (hf.slope_anti_adjacent ha hx hab h)

def collarGridPoint (e : ℝ) (m i : ℕ) : ℝ := e+(i : ℝ)*((1-2*e)/((m : ℝ)+2))

def collarGridSlope (f : ℝ → ℝ) (e : ℝ) (m i : ℕ) : ℝ :=
  collarSecant f (collarGridPoint e m i) (collarGridPoint e m (i+1))

def collarGridSpread (f : ℝ → ℝ) (e : ℝ) (m i : ℕ) : ℝ :=
  collarGridSlope f e m i-collarGridSlope f e m (i+2)

private theorem collarGridPoint_strictMono {e : ℝ} (he : e < 1/2) (m : ℕ) :
    StrictMono (collarGridPoint e m) := by
  intro i j hij
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  exact add_lt_add_left (mul_lt_mul_of_pos_right hij' (div_pos (by linarith) (by positivity))) e

private theorem collarGridPoint_trim {e : ℝ} (he : 0 < e) (he' : e < 1/2)
    (m : ℕ) {i : ℕ} (hi : i ≤ m+2) :
    collarGridPoint e m i ∈ Icc e (1-e) := by
  have ha : 0 < 1-2*e := by linarith
  have hb : 0 < (m : ℝ)+2 := by positivity
  have hi' : (i : ℝ) ≤ (m : ℝ)+2 := by exact_mod_cast hi
  have hm := mul_le_mul_of_nonneg_right hi' (div_nonneg ha.le hb.le)
  rw [mul_div_cancel₀ _ hb.ne'] at hm
  unfold collarGridPoint
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [hm]⟩

private theorem collarGridPoint_unit {e : ℝ} (he : 0 < e) (he' : e < 1/2)
    (m : ℕ) {i : ℕ} (hi : i ≤ m+2) :
    collarGridPoint e m i ∈ Icc (0 : ℝ) 1 := by
  have h := collarGridPoint_trim he he' m hi
  exact ⟨he.le.trans h.1,by linarith [h.2]⟩

theorem collarGrid_window_brackets_actual_secants
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    {e : ℝ} (he : 0 < e) (he' : e < 1/2) {m i : ℕ} (hi : i < m)
    {x y : ℝ} (hx : x ∈ Icc (collarGridPoint e m (i+1)) (collarGridPoint e m (i+2)))
    (hy : y ∈ Icc (collarGridPoint e m (i+1)) (collarGridPoint e m (i+2))) (hxy : x < y) :
    collarGridSlope f e m (i+2) ≤ collarSecant f x y ∧
      collarSecant f x y ≤ collarGridSlope f e m i := by
  have hM := collarGridPoint_strictMono he' m
  have hxa : x ∈ Icc (0 : ℝ) 1 := ⟨(collarGridPoint_unit he he' m (by omega : i+1 ≤ m+2)).1.trans hx.1,
      hx.2.trans (collarGridPoint_unit he he' m (by omega : i+2 ≤ m+2)).2⟩
  have hya : y ∈ Icc (0 : ℝ) 1 := ⟨(collarGridPoint_unit he he' m (by omega : i+1 ≤ m+2)).1.trans hy.1,
      hy.2.trans (collarGridPoint_unit he he' m (by omega : i+2 ≤ m+2)).2⟩
  exact ⟨collar_secant_le_of_ordered_intervals hf hxa
      (collarGridPoint_unit he he' m (by omega : i+2+1 ≤ m+2)) hxy hy.2 (hM (by omega)),
    collar_secant_le_of_ordered_intervals hf (collarGridPoint_unit he he' m (by omega : i ≤ m+2))
      hya (hM (by omega)) hx.1 hxy⟩

private theorem collarGrid_spread_nonneg
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    {e : ℝ} (he : 0 < e) (he' : e < 1/2) {m i : ℕ} (hi : i < m) :
    0 ≤ collarGridSpread f e m i := by
  have hM := collarGridPoint_strictMono he' m
  exact sub_nonneg.mpr (collar_secant_le_of_ordered_intervals hf
    (collarGridPoint_unit he he' m (by omega : i ≤ m+2))
    (collarGridPoint_unit he he' m (by omega : i+2+1 ≤ m+2))
    (hM (by omega)) (hM.monotone (by omega)) (hM (by omega)))

private theorem collarGrid_budget_telescoped (v : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (v i-v (i+2))) = v 0+v 1-v m-v (m+1) := by
  induction m with
  | zero => simp <;> ring
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    change v 0+v 1-v m-v (m+1)+(v m-v (m+2)) = v 0+v 1-v (m+1)-v (m+2)
    ring

private theorem lip_shell_quotient_bound {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) {a b x y : ℝ}
    (hf : LipschitzOnWith B.toNNReal f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    |collarSecant f x y| ≤ B := by
  unfold collarSecant
  rw [abs_div,abs_of_pos (sub_pos.mpr hxy)]
  apply (div_le_iff₀ (sub_pos.mpr hxy)).2
  have h := hf.dist_le_mul y hy x hx
  rwa [Real.coe_toNNReal _ hB,Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hxy)] at h

private theorem collarGrid_bad_count_of_lip_concave
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    {e B η : ℝ} (he : 0 < e) (he' : e < 1/2) (hB : 0 ≤ B)
    (hLip : LipschitzOnWith B.toNNReal f (Icc e (1-e))) (m : ℕ) :
    (((Finset.range m).filter fun i => η < collarGridSpread f e m i).card : ℝ) * η ≤ 4*B := by
  classical
  let S := (Finset.range m).filter (fun i => η < collarGridSpread f e m i)
  have hV (i : ℕ) (hi : i ≤ m+1) : |collarGridSlope f e m i| ≤ B :=
    lip_shell_quotient_bound hB hLip (collarGridPoint_trim he he' m (by omega))
      (collarGridPoint_trim he he' m (by omega)) ((collarGridPoint_strictMono he' m) (by omega))
  calc
    _ = ∑ _i ∈ S, η := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, collarGridSpread f e m i :=
      Finset.sum_le_sum fun i hi => ((Finset.mem_filter.mp hi).2).le
    _ ≤ ∑ i ∈ Finset.range m, collarGridSpread f e m i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ =>
        collarGrid_spread_nonneg hf he he' (Finset.mem_range.mp hi)
    _ = collarGridSlope f e m 0+collarGridSlope f e m 1-
        collarGridSlope f e m m-collarGridSlope f e m (m+1) :=
      collarGrid_budget_telescoped _ _
    _ ≤ _ := by
      have a := (abs_le.mp (hV 0 (by omega))).2
      have b := (abs_le.mp (hV 1 (by omega))).2
      have c := (abs_le.mp (hV m (by omega))).1
      have d := (abs_le.mp (hV (m+1) (by omega))).1
      linarith only [a,b,c,d]

/-- On each actual diameter-normalized convex body, both true
families of boundary secants have uniformly few cells unable to
support a small rotated shear. The bound is independent of mesh size
and of the body, with no differentiability assumption at any vertex. -/
theorem DiameterAlignedBody.actual_boundary_both_bad_windows_uniform (K : DiameterAlignedBody)
    {e η : ℝ} (he : 0 < e) (he' : e < 1/2) (m : ℕ) :
    (((Finset.range m).filter fun i => η < collarGridSpread K.roof e m i).card : ℝ)*η ≤ 8/e ∧
    (((Finset.range m).filter fun i => η < collarGridSpread (fun x => -K.floor x) e m i).card : ℝ)*η ≤ 8/e := by
  obtain ⟨q,hq,hW,_,_,hF,hG⟩ := K.width_trimmed_positive_and_lip e he
  have hRoof := K.y_mem_unit (show planeCart q (K.roof q) ∈ K.carrier from K.roof_mem hq)
  have hFloor := K.y_mem_unit (show planeCart q (K.floor q) ∈ K.carrier from K.floor_mem hq)
  have hW₂ : K.width q ≤ 2 := by
    simp only [planeCart_y] at hRoof hFloor
    unfold DiameterAlignedBody.width
    linarith [hRoof.2,hFloor.1]
  have hCap : 4*(K.width q/e) ≤ 8/e := by
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW₂ he.le) (by norm_num : (0:ℝ)≤4)
    exact h.trans_eq (by ring)
  exact ⟨(collarGrid_bad_count_of_lip_concave K.roof_concave he he'
    (div_nonneg hW.le he.le) hF m).trans hCap,
    (collarGrid_bad_count_of_lip_concave K.floor_convex.neg he he'
    (div_nonneg hW.le he.le) hG m).trans hCap⟩

#print axioms collarGrid_window_brackets_actual_secants
#print axioms DiameterAlignedBody.actual_boundary_both_bad_windows_uniform
end SharpSteklov
