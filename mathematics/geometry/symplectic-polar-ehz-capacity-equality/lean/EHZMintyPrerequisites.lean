import EHZQuarterTurnRigidity
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Exact developing prerequisites for the EHZ nonsmooth Minty step.
The subgradient is the literal inequality, not a differentiability hypothesis.
The existence of graph points is not assumed to follow from this file. -/

noncomputable section
open Set Filter Asymptotics
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace EHZQuarterTurn

section RealMinty
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Literal convex subgradient relation at a finite-valued convex energy. -/
def Supports (H : E → ℝ) (u p : E) : Prop :=
  ∀ v, H u + ⟪p, v - u⟫_ℝ ≤ H v

/-- Objective for the conjugate of \(H+\|\cdot\|^2/2\). -/
def mintyObjective (H : E → ℝ) (x u : E) : ℝ :=
  ⟪x, u⟫_ℝ - H u - ‖u‖ ^ 2 / 2

/-- The actual quadratic comparison behind the Minty point: the
subgradient supplies the full squared-distance gap. -/
theorem minty_objective_gap_of_supports (H : E → ℝ) {x u : E}
    (hu : Supports H u (x - u)) (v : E) :
    mintyObjective H x v + ‖v - u‖ ^ 2 / 2 ≤ mintyObjective H x u := by
  have hh := hu v
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at hh
  unfold mintyObjective
  rw [norm_sub_sq_real, real_inner_comm u v]
  linarith

private theorem mintyObjective_add_left (H : E → ℝ) (x h v : E) :
    mintyObjective H (x + h) v = mintyObjective H x v + ⟪h, v⟫_ℝ := by
  simp only [mintyObjective, inner_add_left]
  ring

/-- Wherever a Minty selection exists for each translated subproblem, its
actual conjugate value has the represented gradient. The proof is quantitative
and does not assume continuity or differentiability of the selection. -/
theorem minty_conjugate_hasFDerivAt (H : E → ℝ) (P : E → E)
    (hGraph : ∀ x, Supports H (P x) (x - P x)) (x : E) :
    HasFDerivAt (fun y => mintyObjective H y (P y)) (innerSL ℝ (P x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : E => mintyObjective H (x + h) (P (x + h)) -
      mintyObjective H x (P x) - innerSL ℝ (P x) h) =O[𝓝 0] fun h => ‖h‖ ^ (2 : ℕ) := by
    apply IsBigO.of_bound'
    refine Eventually.of_forall ?_
    intro h
    let u := P x
    let v := P (x + h)
    let e := mintyObjective H (x + h) v - mintyObjective H x u - ⟪u, h⟫_ℝ
    have hlo : 0 ≤ e := by
      have hv := minty_objective_gap_of_supports H (hGraph (x + h)) u
      change mintyObjective H (x + h) u + ‖u - v‖ ^ 2 / 2 ≤
        mintyObjective H (x + h) v at hv
      rw [mintyObjective_add_left, real_inner_comm u h] at hv
      dsimp only [e]
      linarith [sq_nonneg ‖u-v‖]
    have hu : e ≤ ⟪h, v - u⟫_ℝ - ‖v - u‖ ^ 2 / 2 := by
      have hv := minty_objective_gap_of_supports H (hGraph x) v
      change mintyObjective H x v + ‖v - u‖ ^ 2 / 2 ≤ mintyObjective H x u at hv
      dsimp only [e]
      rw [mintyObjective_add_left, inner_sub_right, real_inner_comm u h]
      linarith
    have hcomp := sq_nonneg ‖(v - u) - h‖
    rw [norm_sub_sq_real, real_inner_comm h (v - u)] at hcomp
    have hab : e ≤ ‖h‖ ^ 2 / 2 := by linarith
    rw [innerSL_apply]
    change ‖e‖ ≤ ‖‖h‖ ^ (2 : ℕ)‖
    rw [Real.norm_of_nonneg hlo, Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    linarith [sq_nonneg ‖h‖]
  exact hO.trans_isLittleO (isLittleO_norm_pow_id (n := 2) (by decide))

private theorem mintyObjective_homogeneous (H : E → ℝ)
    (hHom : ∀ (r : ℝ) u, H (r • u) = r ^ 2 * H u) (r : ℝ) (x u : E) :
    mintyObjective H (r • x) (r • u) = r ^ 2 * mintyObjective H x u := by
  unfold mintyObjective
  rw [real_inner_smul_left, real_inner_smul_right, hHom, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- All-real two-homogeneity of the actual conjugate value descends from the
gauge energy. At scale zero use the attained maximum against zero; elsewhere
compare the two exact optimizing subproblems by inverse scaling. -/
theorem minty_conjugate_homogeneous (H : E → ℝ) (P : E → E)
    (hGraph : ∀ x, Supports H (P x) (x - P x))
    (hNonnegative : ∀ u, 0 ≤ H u)
    (hHom : ∀ (r : ℝ) u, H (r • u) = r ^ 2 * H u) :
    ∀ (r : ℝ) x, mintyObjective H (r • x) (P (r • x)) =
      r ^ 2 * mintyObjective H x (P x) := by
  intro r x
  have opt (y v : E) : mintyObjective H y v ≤ mintyObjective H y (P y) := by
    have h := minty_objective_gap_of_supports H (hGraph y) v
    linarith [sq_nonneg ‖v - P y‖]
  by_cases hr : r = 0
  · subst r
    have hzero : H 0 = 0 := by simpa using hHom 0 (0 : E)
    have hp : mintyObjective H (0 : E) (P 0) = 0 := by
      have hAtZero : mintyObjective H (0 : E) 0 = 0 := by
        simp [mintyObjective, hzero]
      have h₁ := opt (0 : E) 0
      rw [hAtZero] at h₁
      have h₂ : mintyObjective H (0 : E) (P 0) ≤ 0 := by
        unfold mintyObjective
        rw [inner_zero_left]
        linarith [hNonnegative (P 0), sq_nonneg ‖P 0‖]
      exact le_antisymm h₂ h₁
    simpa using hp
  · apply le_antisymm
    · let v : E := r⁻¹ • P (r • x)
      have hv : r • v = P (r • x) := by
        dsimp [v]
        rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
      calc
        mintyObjective H (r • x) (P (r • x)) = mintyObjective H (r • x) (r • v) := by rw [hv]
        _ = r ^ 2 * mintyObjective H x v := mintyObjective_homogeneous H hHom r x v
        _ ≤ r ^ 2 * mintyObjective H x (P x) := mul_le_mul_of_nonneg_left (opt x v) (sq_nonneg r)
    · rw [← mintyObjective_homogeneous H hHom r x (P x)]
      exact opt (r • x) (r • P x)

end RealMinty

section ComplexMinty
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The literal simultaneous graph rotation is transported to the quarter-turn
law by addition of the two Minty coordinates and the uniqueness of the first
coordinate. No equivariance hypothesis on P itself is taken. -/
theorem quarter_turn_law_of_rotated_minty_graph
    (G : E → E → Prop) (P : E → E) (a : ℝ)
    (hMem : ∀ x, G (P x) (x - P x))
    (hUnique : ∀ x u p, G u p → u + p = x → u = P x)
    (hRot : ∀ u p, G u p →
      G (a • u + a • (Complex.I • p)) (a • p + a • (Complex.I • u))) :
    ∀ x, P (quarterMultiplier a • x) =
      a • P x + a • (Complex.I • (x - P x)) := by
  intro x
  let u : E := P x
  let p : E := x - P x
  have hp : u + p = x := by dsimp [u, p]; abel
  have hs : (a • u + a • (Complex.I • p)) + (a • p + a • (Complex.I • u)) =
      quarterMultiplier a • x := by
    have hc (r : ℝ) (v : E) : (r : ℂ) • v = r • v := algebraMap_smul ℂ r v
    rw [← hp]
    simp only [← hc, quarterMultiplier, smul_add, smul_smul]
    module
  exact (hUnique _ _ _ (hRot u p (hMem x)) hs).symm

end ComplexMinty

end EHZQuarterTurn

#print axioms EHZQuarterTurn.minty_objective_gap_of_supports
#print axioms EHZQuarterTurn.minty_conjugate_hasFDerivAt
#print axioms EHZQuarterTurn.minty_conjugate_homogeneous
#print axioms EHZQuarterTurn.quarter_turn_law_of_rotated_minty_graph
