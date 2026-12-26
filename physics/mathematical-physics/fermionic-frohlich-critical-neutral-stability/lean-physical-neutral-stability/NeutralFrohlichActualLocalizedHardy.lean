import NeutralFrohlichActualHardyCutoff

/-! Actual disjoint Euclidean localization of the one-centre Hardy inequality.
The analytic one-centre Hilbert-valued inequality is input, in operator norm
with an allowed universal dimensional constant H; all nearest-anchor weights,
finite disjoint cutoffs, gradient product estimates, cap and mixed
integrability are derived on physical Lebesgue space. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def physicalKineticDensity (u : PhysSpace → E) (x : PhysSpace) : ℝ :=
  ‖fderiv ℝ u x‖^2

def physicalMassDensity (u : PhysSpace → E) (x : PhysSpace) : ℝ :=
  ‖u x‖^2

def anchorScale {n : ℕ} [Nontrivial (Fin n)] (a : Fin n → PhysSpace) (i : Fin n) : ℝ :=
  nearestSeparation a i/4

def localizedProbe {n : ℕ} [Nontrivial (Fin n)] (a : Fin n → PhysSpace)
    (u : PhysSpace → E) (i : Fin n) (x : PhysSpace) : E :=
  hardyCutoff (anchorScale a i) (a i) x • u x

def nearestAnchorWeight {n : ℕ} (a : Fin n → PhysSpace) (x : PhysSpace) : ℝ :=
  ∑ j, (actualVoronoi a j).indicator (fun y => (dist y (a j))⁻¹^2) x

theorem nearest_anchor_weight_at_cell {n : ℕ} (a : Fin n → PhysSpace) (i : Fin n)
    (x : PhysSpace) (hi : x∈actualVoronoi a i) :
    nearestAnchorWeight a x = (dist x (a i))⁻¹^2 := by
  classical
  unfold nearestAnchorWeight
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · intro j hj hji
    exact indicator_of_notMem (fun hjm => Set.disjoint_left.mp (actual_voronoi_disjoint a hji) hjm hi) _
  · intro hi'
    exact False.elim (hi' (Finset.mem_univ _))

theorem nearest_anchor_weight_nonneg {n : ℕ} (a : Fin n → PhysSpace) (x : PhysSpace) :
    0 ≤ nearestAnchorWeight a x := by
  unfold nearestAnchorWeight
  exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun y _ => sq_nonneg _) x

theorem localized_probe_contDiff {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (u : PhysSpace → E) (hu : ContDiff ℝ 1 u) (i : Fin n) :
    ContDiff ℝ 1 (localizedProbe a u i) :=
  (hardyCutoff_contDiff _ _).smul hu

theorem localized_probe_deriv {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (u : PhysSpace → E) (hu : ContDiff ℝ 1 u) (i : Fin n) (x : PhysSpace) :
    fderiv ℝ (localizedProbe a u i) x =
      (fderiv ℝ (hardyCutoff (anchorScale a i) (a i)) x).smulRight (u x)
      + hardyCutoff (anchorScale a i) (a i) x • fderiv ℝ u x := by
  simpa [localizedProbe,add_comm] using (((hardyCutoff_contDiff (anchorScale a i) (a i)).differentiable (by norm_num) x).hasFDerivAt.smul
    ((hu.differentiable (by norm_num) x).hasFDerivAt)).fderiv

theorem localized_probe_off_ball {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (i : Fin n) (x : PhysSpace)
    (hx : x ∉ Metric.ball (a i) (anchorScale a i)) :
    localizedProbe a u i x = 0 ∧ fderiv ℝ (localizedProbe a u i) x = 0 := by
  have hs : 0 < anchorScale a i := div_pos (nearestSeparation_pos a ha i) (by norm_num)
  have hz := hardyCutoff_zero_outside _ hs (a i) x (le_of_not_gt hx)
  constructor
  · simp [localizedProbe,hz.1]
  · rw [localized_probe_deriv a u hu i x,hz.1,hz.2]
    ext y
    simp

theorem localized_probe_compactSupport {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (i : Fin n) :
    HasCompactSupport (localizedProbe a u i) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (a i) (anchorScale a i))
  intro x hx
  by_contra! hx'
  exact hx (localized_probe_off_ball a ha u hu i x
    (fun hm => hx' (Metric.ball_subset_closedBall hm))).1

theorem localized_kinetic_bound_cell {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (i : Fin n) (x : PhysSpace)
    (hx : x ∈ Metric.ball (a i) (anchorScale a i)) :
    physicalKineticDensity (localizedProbe a u i) x ≤
      2*physicalKineticDensity u x +
        32*actualVoronoiWeight a (anchorScale a) x*physicalMassDensity u x := by
  have hs : 0 < anchorScale a i := div_pos (nearestSeparation_pos a ha i) (by norm_num)
  have hi := nearest_anchor_ball_inside_cell a ha i hx
  have hW : actualVoronoiWeight a (anchorScale a) x = (anchorScale a i)⁻¹^2 := by
    rw [actual_voronoi_weight_at_cell a _ i x hi,capWeight,← dist_eq_norm,
      max_eq_left (le_of_lt hx)]
  have hd := hardyCutoff_gradient_bound (anchorScale a i) hs (a i) x
  have hc0 := hardyCutoff_nonneg (anchorScale a i) (a i) x
  have hc1 := hardyCutoff_le_one (anchorScale a i) (a i) x
  have hNorm : ‖fderiv ℝ (localizedProbe a u i) x‖ ≤
      4*(anchorScale a i)⁻¹*‖u x‖+‖fderiv ℝ u x‖ := by
    rw [localized_probe_deriv a u hu i x]
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,Real.norm_of_nonneg hc0]
    have h1 := mul_le_mul_of_nonneg_right hd (norm_nonneg (u x))
    have h2 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (fderiv ℝ u x))
    linarith
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  unfold physicalKineticDensity physicalMassDensity
  rw [hW]
  nlinarith only [hSq, sq_nonneg (4*(anchorScale a i)⁻¹*‖u x‖ - ‖fderiv ℝ u x‖)]

theorem localized_kinetic_sum_pointwise {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (x : PhysSpace) :
    (∑ i,physicalKineticDensity (localizedProbe a u i) x) ≤
      2*physicalKineticDensity u x +
        32*actualVoronoiWeight a (anchorScale a) x*physicalMassDensity u x := by
  classical
  by_cases h : ∃ i, x ∈ Metric.ball (a i) (anchorScale a i)
  · obtain ⟨i,hi⟩ := h
    have hjzero : ∀ j≠i, physicalKineticDensity (localizedProbe a u j) x = 0 := by
      intro j hj
      have hnot : x ∉ Metric.ball (a j) (anchorScale a j) := fun hz =>
        Set.disjoint_left.mp (actual_voronoi_disjoint a hj)
          (nearest_anchor_ball_inside_cell a ha j hz) (nearest_anchor_ball_inside_cell a ha i hi)
      simp [physicalKineticDensity,(localized_probe_off_ball a ha u hu j x hnot).2]
    rw [Finset.sum_eq_single i]
    · exact localized_kinetic_bound_cell a ha u hu i x hi
    · intro j _ hj
      exact hjzero j hj
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · push_neg at h
    have hz : ∀ j, physicalKineticDensity (localizedProbe a u j) x = 0 := by
      intro j
      simp [physicalKineticDensity,(localized_probe_off_ball a ha u hu j x (h j)).2]
    simp_rw [hz]
    simp only [Finset.sum_const_zero]
    unfold physicalKineticDensity physicalMassDensity
    have hW := voronoi_weight_nonneg a (anchorScale a) x
    positivity

def oneCenterMass {n : ℕ} [Nontrivial (Fin n)] (a : Fin n → PhysSpace)
    (u : PhysSpace → E) (i : Fin n) (x : PhysSpace) : ℝ :=
  (dist x (a i))⁻¹^2*physicalMassDensity (localizedProbe a u i) x

theorem nearest_mass_cutoff_pointwise {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E) (x : PhysSpace) :
    nearestAnchorWeight a x*physicalMassDensity u x ≤
      4*(∑ i,oneCenterMass a u i x)+
        4*actualVoronoiWeight a (anchorScale a) x*physicalMassDensity u x := by
  classical
  obtain ⟨i,hi⟩ := actual_voronoi_cover a x
  rw [nearest_anchor_weight_at_cell a i x hi]
  have hs : 0<anchorScale a i := div_pos (nearestSeparation_pos a ha i) (by norm_num)
  have hnon : ∀ j, 0 ≤ oneCenterMass a u j x := by
    intro j
    unfold oneCenterMass physicalMassDensity
    positivity
  have hm : 0≤physicalMassDensity u x := sq_nonneg _
  by_cases h : dist x (a i) ≤ anchorScale a i/2
  · have hc := hardyCutoff_half_lower _ hs (a i) x h
    have hc0 := hardyCutoff_nonneg (anchorScale a i) (a i) x
    have hh : (1:ℝ) ≤ 4*(hardyCutoff (anchorScale a i) (a i) x)^2 := by nlinarith
    have hp := mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg (dist x (a i))⁻¹) hm)
    have h1 : (dist x (a i))⁻¹^2*physicalMassDensity u x ≤ 4*oneCenterMass a u i x := by
      unfold oneCenterMass physicalMassDensity localizedProbe
      rw [norm_smul,Real.norm_of_nonneg hc0,mul_pow]
      dsimp [physicalMassDensity] at hp
      nlinarith only [hp]
    exact h1.trans (by
      have h2 := Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
      have h3 := mul_nonneg (mul_nonneg (show 0≤(4:ℝ) by norm_num)
        (voronoi_weight_nonneg a (anchorScale a) x)) hm
      linarith)
  · have h1 := inverse_square_outside_half_ball a (anchorScale a) i x hi hs (le_of_lt (lt_of_not_ge h))
    have hh := mul_le_mul_of_nonneg_right h1 hm
    have h2 := Finset.sum_nonneg (fun j (_: j ∈ (Finset.univ : Finset (Fin n))) => hnon j)
    linarith

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.nearest_anchor_weight_at_cell
#print axioms NeutralFrohlichGram.localized_probe_contDiff
#print axioms NeutralFrohlichGram.localized_probe_deriv
#print axioms NeutralFrohlichGram.localized_probe_off_ball
#print axioms NeutralFrohlichGram.localized_probe_compactSupport
#print axioms NeutralFrohlichGram.localized_kinetic_bound_cell
#print axioms NeutralFrohlichGram.localized_kinetic_sum_pointwise
#print axioms NeutralFrohlichGram.nearest_mass_cutoff_pointwise
