import NeutralFrohlichActualMainFromFieldAndSpin
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Actual three-dimensional Voronoi cap moment in (5.2). The finite
constant is the genuine unit-cap integral; we prove its finiteness and
exact dilation power, not the optional explicit numerical value 10π/3.
The cap uses max(s,dist) so its value at the anchor has the intended
finite saturated value, including at zero distance. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace NeutralFrohlichGram
abbrev PhysSpace := EuclideanSpace ℝ (Fin 3)

def capWeight (s : ℝ) (a x : PhysSpace) : ℝ := (max s ‖x-a‖)⁻¹^2
def capMomentDensity (s : ℝ) (a x : PhysSpace) : ℝ := (max s ‖x-a‖)⁻¹^5
def unitCapIntegral : ℝ := ∫ x : PhysSpace, capMomentDensity 1 0 x

theorem capWeight_rpow_eq_moment (s : ℝ) (a x : PhysSpace) (hs : 0 < s) :
    (capWeight s a x) ^ (5/2 : ℝ) = capMomentDensity s a x := by
  unfold capWeight capMomentDensity
  have h : 0 ≤ (max s ‖x-a‖)⁻¹ := inv_nonneg.mpr (le_trans hs.le (le_max_left _ _))
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

theorem unit_cap_integrable : Integrable (capMomentDensity 1 0) volume := by
  have h := integrable_one_add_norm (E := PhysSpace) (μ := volume) (r := 5) (by norm_num)
  apply (h.const_mul 32).mono'
  · apply Measurable.aestronglyMeasurable
    unfold capMomentDensity
    fun_prop
  · apply Filter.Eventually.of_forall
    intro x
    unfold capMomentDensity
    simp only [sub_zero, Real.rpow_neg (show 0 ≤ 1+‖x‖ by positivity)]
    have hm : 0 < max (1:ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hm' : 0 < 1+‖x‖ := by positivity
    have hm2 : (1+‖x‖)/2 ≤ max (1:ℝ) ‖x‖ := by
      have h1 := le_max_left (1:ℝ) ‖x‖
      have h2 := le_max_right (1:ℝ) ‖x‖
      linarith
    have hi : (max (1:ℝ) ‖x‖)⁻¹ ≤ 2*(1+‖x‖)⁻¹ := by
      have h1 := one_div_le_one_div_of_le (show 0 < (1+‖x‖)/2 by positivity) hm2
      simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hm.le) _)]
    have hp := pow_le_pow_left₀ (inv_nonneg.mpr hm.le) hi 5
    rw [mul_pow] at hp
    norm_num at hp
    simpa [inv_pow] using hp

theorem cap_moment_scale_pointwise (s : ℝ) (hs : 0 < s) (x : PhysSpace) :
    capMomentDensity s 0 (s • x) = (s⁻¹)^5*capMomentDensity 1 0 x := by
  unfold capMomentDensity
  simp only [sub_zero, norm_smul, Real.norm_of_nonneg hs.le]
  have he : max s (s*‖x‖) = s*max 1 ‖x‖ := by
    rw [mul_max_of_nonneg _ _ hs.le, mul_one]
  rw [he, mul_inv_rev, mul_pow]
  ring

theorem cap_moment_center_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (capMomentDensity s 0) volume := by
  have h : Integrable (fun x : PhysSpace => capMomentDensity s 0 (s • x)) volume :=
    (unit_cap_integrable.const_mul ((s⁻¹)^5)).congr
      (Filter.Eventually.of_forall fun x => (cap_moment_scale_pointwise s hs x).symm)
  exact (integrable_comp_smul_iff volume _ hs.ne').mp h

theorem actual_cap_moment_integrable (s : ℝ) (hs : 0 < s) (a : PhysSpace) :
    Integrable (capMomentDensity s a) volume := by
  have h := (cap_moment_center_integrable s hs).comp_sub_right a
  apply h.congr
  exact Filter.Eventually.of_forall fun x => by simp [capMomentDensity]

theorem unit_cap_integral_nonneg : 0 ≤ unitCapIntegral :=
  integral_nonneg fun _x => pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _))) _

theorem actual_cap_moment_integral (s : ℝ) (hs : 0 < s) (a : PhysSpace) :
    (∫ x : PhysSpace, capMomentDensity s a x) = unitCapIntegral*(s⁻¹)^2 := by
  have hScale := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (capMomentDensity s 0) s (hR := hs.le)
  have hdim : Module.finrank ℝ PhysSpace = 3 := by simp [PhysSpace]
  rw [hdim, smul_eq_mul] at hScale
  simp_rw [cap_moment_scale_pointwise s hs] at hScale
  rw [integral_const_mul] at hScale
  change (s⁻¹)^5*unitCapIntegral = (s^3)⁻¹*∫ x, capMomentDensity s 0 x at hScale
  have ht : (∫ x : PhysSpace, capMomentDensity s a x) = ∫ x, capMomentDensity s 0 x := by
    simpa [capMomentDensity] using integral_sub_right_eq_self (μ := volume) (capMomentDensity s 0) a
  rw [ht]
  have h1 : (s^3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hs.ne')
  apply (mul_left_cancel₀ h1)
  rw [← hScale]
  field_simp [hs.ne']

/-- Deterministic Voronoi tie rule, ordered by the actual finite label. -/
def actualVoronoi {n : ℕ} (a : Fin n → PhysSpace) (i : Fin n) : Set PhysSpace :=
  {x | (∀ j, dist x (a i) ≤ dist x (a j)) ∧
    ∀ j, j < i → dist x (a i) < dist x (a j)}

theorem actual_voronoi_measurable {n : ℕ} (a : Fin n → PhysSpace) (i : Fin n) :
    MeasurableSet (actualVoronoi a i) := by
  have hEq : actualVoronoi a i =
      (⋂ j, {x | dist x (a i) ≤ dist x (a j)}) ∩
      (⋂ j, if j < i then {x | dist x (a i) < dist x (a j)} else univ) := by
    ext x
    simp only [actualVoronoi, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨h1,fun j => ?_⟩
      by_cases hj : j < i
      · simpa [hj] using h2 j hj
      · simp [hj]
    · rintro ⟨h1,h2⟩
      exact ⟨h1,fun j hj => by simpa [hj] using h2 j⟩
  rw [hEq]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  · apply MeasurableSet.iInter
    intro j
    split
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact MeasurableSet.univ

theorem actual_voronoi_disjoint {n : ℕ} (a : Fin n → PhysSpace) :
    Pairwise (fun i j => Disjoint (actualVoronoi a i) (actualVoronoi a j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact (not_lt_of_ge (hi.1 j)) (hj.2 i h)
  · exact (not_lt_of_ge (hj.1 i)) (hi.2 j h)

def actualVoronoiWeight {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (x : PhysSpace) : ℝ := ∑ j, (actualVoronoi a j).indicator (capWeight (s j) (a j)) x

theorem voronoi_weight_nonneg {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (x : PhysSpace) : 0 ≤ actualVoronoiWeight a s x := by
  unfold actualVoronoiWeight
  apply Finset.sum_nonneg
  intro i hi
  exact indicator_nonneg (fun y _ => sq_nonneg _) _

theorem voronoi_weight_moment_pointwise {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (hs : ∀ j, 0 < s j) (x : PhysSpace) :
    actualVoronoiWeight a s x ^ (5/2 : ℝ) =
      ∑ j, (actualVoronoi a j).indicator (capMomentDensity (s j) (a j)) x := by
  classical
  unfold actualVoronoiWeight
  by_cases he : ∃ j, x ∈ actualVoronoi a j
  · obtain ⟨i,hi⟩ := he
    have hz : ∀ j, j≠i → x ∉ actualVoronoi a j :=
      fun j hj hmem => Set.disjoint_left.mp (actual_voronoi_disjoint a hj) hmem hi
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i,
      indicator_of_mem hi, indicator_of_mem hi, capWeight_rpow_eq_moment _ _ _ (hs i)]
    all_goals first
      | intro j hju hj; exact indicator_of_notMem (hz j hj) _
      | intro h; exact False.elim (h (Finset.mem_univ i))
  · push_neg at he
    simp only [indicator_of_notMem (he _), Finset.sum_const_zero, Real.zero_rpow
      (show (5/2:ℝ) ≠ 0 by norm_num)]

theorem actual_voronoi_cap_moment_bound {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) :
    Integrable (fun x => actualVoronoiWeight a s x ^ (5/2 : ℝ)) volume ∧
    (∫ x : PhysSpace, actualVoronoiWeight a s x ^ (5/2 : ℝ)) ≤
      unitCapIntegral*(∑ i, (s i)⁻¹^2) := by
  constructor
  · apply (integrable_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ =>
      (actual_cap_moment_integrable (s i) (hs i) (a i)).indicator (actual_voronoi_measurable a i))).congr
    exact Filter.Eventually.of_forall fun x => (voronoi_weight_moment_pointwise a s hs x).symm
  · simp_rw [voronoi_weight_moment_pointwise a s hs]
    rw [integral_finset_sum _ fun i _ =>
      (actual_cap_moment_integrable (s i) (hs i) (a i)).indicator (actual_voronoi_measurable a i)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [integral_indicator (actual_voronoi_measurable a i), ← actual_cap_moment_integral (s i) (hs i) (a i)]
    exact setIntegral_le_integral (actual_cap_moment_integrable (s i) (hs i) (a i))
      (Filter.Eventually.of_forall fun x => pow_nonneg (inv_nonneg.mpr (le_trans (hs i).le (le_max_left _ _))) _)

theorem actual_voronoi_nearest_scale_cap_moment {n : ℕ} (a : Fin n → PhysSpace)
    (e : Fin n → ℝ) (he : ∀ i, 0 < e i) :
    (∫ x : PhysSpace, actualVoronoiWeight a (fun i => e i/4) x ^ (5/2 : ℝ)) ≤
      (16*unitCapIntegral)*(∑ i,(e i)⁻¹^2) := by
  have h := (actual_voronoi_cap_moment_bound a (fun i => e i/4) (fun i => div_pos (he i) (by norm_num))).2
  refine h.trans_eq ?_
  have heq : ∀ i, ((e i/4)⁻¹)^2 = 16*((e i)⁻¹)^2 := by
    intro i
    field_simp [(he i).ne']
    ring
  simp_rw [heq]
  rw [← Finset.mul_sum]
  ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.capWeight_rpow_eq_moment
#print axioms NeutralFrohlichGram.unit_cap_integrable
#print axioms NeutralFrohlichGram.actual_cap_moment_integrable
#print axioms NeutralFrohlichGram.actual_cap_moment_integral
#print axioms NeutralFrohlichGram.actual_voronoi_measurable
#print axioms NeutralFrohlichGram.actual_voronoi_disjoint
#print axioms NeutralFrohlichGram.voronoi_weight_moment_pointwise
#print axioms NeutralFrohlichGram.actual_voronoi_cap_moment_bound
#print axioms NeutralFrohlichGram.actual_voronoi_nearest_scale_cap_moment

