import FBMCausalNoise
import FBMNormalization
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Exact infinite Gaussian latent kernels. Each fast coordinate retains its own
noise channel; each slow subsystem uses just one square-summable aggregate
vector. Applying an isonormal Gaussian map yields its finite-dimensional
state law. This file does not assert that such a map has already been built.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

theorem inner_residual_fast {b r l t s : ℝ} (hr : 0 < r) (hrl : r < l) (ht : t ≤ s) :
    ⟪residualVector b r l t hr (hr.trans hrl), fastVector l s (hr.trans hrl)⟫_ℝ = 0 := by
  unfold residualVector
  rw [inner_sub_left, real_inner_smul_left, inner_slow_fast hr hrl ht,
    inner_fastVector (hr.trans hrl) ht, sub_self]

/-- Exact correlation of the residuals before dividing by sigma.
Both fast pieces cancel at every lag, not merely at a fixed sampled time. -/
theorem inner_residualVector {b r l t s : ℝ} (hr : 0 < r) (hrl : r < l) (ht : t ≤ s) :
    ⟪residualVector b r l t hr (hr.trans hrl), residualVector b r l s hr (hr.trans hrl)⟫_ℝ =
      (b^2*l/(r*(r+l)^2)) * Real.exp (-r*(s-t)) := by
  have hl := hr.trans hrl
  change ⟪slowVector b r l t hr hl - (b/(r+l)) • fastVector l t hl,
    residualVector b r l s hr hl⟫_ℝ = _
  rw [inner_sub_left, real_inner_smul_left, inner_fast_residual hr hrl ht]
  change ⟪slowVector b r l t hr hl, slowVector b r l s hr hl -
      (b/(r+l)) • fastVector l s hl⟫_ℝ - _ = _
  rw [inner_sub_right, real_inner_smul_right, inner_slowVector hr hrl ht,
    inner_slow_fast hr hrl ht]
  have hsq : 0 < l^2-r^2 := sub_pos.mpr (pow_lt_pow_left₀ hrl hr.le two_ne_zero)
  field_simp [hr.ne', hsq.ne', (sub_pos.mpr hrl).ne', (add_pos hr hl).ne']
  ring

abbrev Channel := Bool × ℕ
abbrev WhiteChannels := lp (fun _ : Channel ↦ WhiteTime) 2

def blockRow (i : Bool) (v : ℕ → WhiteTime) (k : Channel) : WhiteTime :=
  if k.1 = i then v k.2 else 0

theorem memℓp_blockRow (i : Bool) (v : ℕ → WhiteTime)
    (h : Summable (fun n ↦ ‖v n‖^2)) : Memℓp (blockRow i v) 2 := by
  apply memℓp_gen
  have hp : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  simp only [hp, Real.rpow_two]
  refine (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2 ⟨?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simpa [blockRow, hj] using h
    · simpa [blockRow, hj] using (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
  · exact summable_of_finite_support (Set.toFinite _)

def blockVector (i : Bool) (v : ℕ → WhiteTime) (h : Summable (fun n ↦ ‖v n‖^2)) :
    WhiteChannels := ⟨blockRow i v, memℓp_blockRow i v h⟩

@[simp] theorem blockVector_apply (i : Bool) (v : ℕ → WhiteTime)
    (h : Summable (fun n ↦ ‖v n‖^2)) (k : Channel) :
    blockVector i v h k = blockRow i v k := rfl

theorem block_inner_same (i : Bool) (v w : ℕ → WhiteTime)
    (hv : Summable (fun n ↦ ‖v n‖^2)) (hw : Summable (fun n ↦ ‖w n‖^2)) :
    ⟪blockVector i v hv, blockVector i w hw⟫_ℝ = ∑' n, ⟪v n, w n⟫_ℝ := by
  rw [lp.inner_eq_tsum, (lp.summable_inner (𝕜 := ℝ) (blockVector i v hv) (blockVector i w hw)).tsum_prod]
  cases i <;> simp [tsum_fintype, Fintype.univ_bool, blockRow]

theorem block_inner_other {i j : Bool} (hij : i ≠ j) (v w : ℕ → WhiteTime)
    (hv : Summable (fun n ↦ ‖v n‖^2)) (hw : Summable (fun n ↦ ‖w n‖^2)) :
    ⟪blockVector i v hv, blockVector j w hw⟫_ℝ = 0 := by
  rw [lp.inner_eq_tsum]
  have hp (k : Channel) : ⟪blockVector i v hv k, blockVector j w hw k⟫_ℝ = 0 := by
    by_cases hk : k.1 = i
    · simp [blockRow, hk, hij]
    · simp [blockRow, hk]
  simp_rw [hp, tsum_zero]

def paperFast (H : PositiveHurst) (n : ℕ) (t : ℝ) : WhiteTime :=
  fastVector (fastRate H.h n) t (paper_rate_fast_pos H n)

def paperSlow (H : PositiveHurst) (i : Bool) (n : ℕ) (t : ℝ) : WhiteTime :=
  slowVector (coupling H.h i n) (slowRate H.h i) (fastRate H.h n) t
    (paper_rate_slow_pos H i) (paper_rate_fast_pos H n)

def paperResidual (H : PositiveHurst) (i : Bool) (n : ℕ) (t : ℝ) : WhiteTime :=
  residualVector (coupling H.h i n) (slowRate H.h i) (fastRate H.h n) t
    (paper_rate_slow_pos H i) (paper_rate_fast_pos H n)

lemma paperSlow_normSq (H : PositiveHurst) (i : Bool) (n : ℕ) (t : ℝ) :
    ‖paperSlow H i n t‖^2 =
      (slowMass H.h i / slowRate H.h i) *
        (binomTail H.h n * fastRate H.h n - slowRate H.h i * binomTail H.h n) := by
  unfold paperSlow
  rw [slowVector_norm_sq (paper_rate_slow_pos H i) (paper_rate_gap H i n), paper_coupling_sq H i n]
  have hs := paper_rate_slow_pos H i
  have hf := paper_rate_fast_pos H n
  field_simp [hs.ne', (add_pos hs hf).ne']
  ring

lemma paperSlow_summable (H : PositiveHurst) (i : Bool) (t : ℝ) :
    Summable (fun n ↦ ‖paperSlow H i n t‖^2) := by
  simp_rw [paperSlow_normSq]
  exact ((paper_summable_lambda H).sub
    ((summable_binomTail H.h H.hhalf H.hone).mul_left _)).mul_left _

lemma paperResidual_normSq (H : PositiveHurst) (i : Bool) (n : ℕ) (t : ℝ) :
    ‖paperResidual H i n t‖^2 = sigmaTerm H.h i n := by
  unfold paperResidual
  rw [← real_inner_self_eq_norm_sq,
    inner_residualVector (paper_rate_slow_pos H i) (paper_rate_gap H i n) le_rfl]
  simp [sigmaTerm]

lemma paperResidual_summable (H : PositiveHurst) (i : Bool) (t : ℝ) :
    Summable (fun n ↦ ‖paperResidual H i n t‖^2) := by
  simp_rw [paperResidual_normSq]
  exact paper_summable_sigmaTerm H i

def aggregateSlow (H : PositiveHurst) (i : Bool) (t : ℝ) : WhiteChannels :=
  blockVector i (fun n ↦ paperSlow H i n t) (paperSlow_summable H i t)

def aggregateU (H : PositiveHurst) (i : Bool) (t : ℝ) : WhiteChannels :=
  (1/sigma H.h i) • blockVector i (fun n ↦ paperResidual H i n t)
    (paperResidual_summable H i t)

def aggregateFast (H : PositiveHurst) (i : Bool) (n : ℕ) (t : ℝ) : WhiteChannels :=
  lp.single 2 (i,n) (paperFast H n t)

def aggregateX (H : PositiveHurst) (t : ℝ) : WhiteChannels :=
  aggregateSlow H true t + aggregateSlow H false t

theorem aggregateFast_cov (H : PositiveHurst) {i j : Bool} {n m : ℕ} {t s : ℝ} :
    ⟪aggregateFast H i n t, aggregateFast H j m s⟫_ℝ =
      if (i,n) = (j,m) then Real.exp (-fastRate H.h n * |s-t|) else 0 := by
  unfold aggregateFast
  rw [lp.inner_single_left]
  split_ifs with he
  · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    rw [lp.single_apply_self]
    exact inner_fastVector_all (paper_rate_fast_pos H n)
  · rw [lp.single_apply_ne 2 (j,m) _ he, inner_zero_right]

theorem aggregateU_fast_zero_later (H : PositiveHurst) (i j : Bool) (n : ℕ) {t s : ℝ} (ht : t ≤ s) :
    ⟪aggregateU H i t, aggregateFast H j n s⟫_ℝ = 0 := by
  unfold aggregateU aggregateFast
  rw [real_inner_smul_left, lp.inner_single_right, blockVector_apply]
  by_cases h : j = i
  · rw [blockRow, if_pos h]
    rw [paperResidual, paperFast, inner_residual_fast (paper_rate_slow_pos H i) (paper_rate_gap H i n) ht,
      mul_zero]
  · simp [blockRow, h]

theorem aggregateFast_U_cov (H : PositiveHurst) (i j : Bool) (n : ℕ) {t s : ℝ} (ht : t ≤ s) :
    ⟪aggregateFast H i n t, aggregateU H j s⟫_ℝ =
      if i = j then
        (1/sigma H.h j) * (kappa H.h j n + coupling H.h j n/(fastRate H.h n-slowRate H.h j)) *
          (Real.exp (-slowRate H.h j*(s-t))-Real.exp (-fastRate H.h n*(s-t)))
      else 0 := by
  unfold aggregateFast aggregateU
  rw [real_inner_smul_right, lp.inner_single_left, blockVector_apply]
  split_ifs with hij
  · rw [blockRow, if_pos hij, paperResidual, paperFast,
      inner_fast_residual (paper_rate_slow_pos H j) (paper_rate_gap H j n) ht, kappa]
    ring
  · simp [blockRow, hij]

theorem aggregateU_cov (H : PositiveHurst) (i j : Bool) {t s : ℝ} (ht : t ≤ s) :
    ⟪aggregateU H i t, aggregateU H j s⟫_ℝ =
      if i = j then Real.exp (-slowRate H.h i*(s-t)) else 0 := by
  unfold aggregateU
  simp only [real_inner_smul_left, real_inner_smul_right]
  split_ifs with hij
  · subst j
    rw [block_inner_same]
    have hR (n : ℕ) :
      ⟪paperResidual H i n t, paperResidual H i n s⟫_ℝ =
        sigmaTerm H.h i n * Real.exp (-slowRate H.h i*(s-t)) := by
      unfold paperResidual
      rw [inner_residualVector (paper_rate_slow_pos H i) (paper_rate_gap H i n) ht]
      rfl
    simp_rw [hR]
    rw [tsum_mul_right]
    have hσ : sigma H.h i ≠ 0 := (paper_sigma_pos H i).ne'
    have hsq : sigma H.h i ^ 2 = ∑' n, sigmaTerm H.h i n := by
      exact Real.sq_sqrt (tsum_nonneg (fun n ↦ (paper_sigmaTerm_pos H i n).le))
    rw [← hsq]
    field_simp [hσ]
  · rw [block_inner_other hij]
    simp

theorem paperSlow_allLag (H : PositiveHurst) (i : Bool) (n : ℕ) (t s : ℝ) :
    ⟪paperSlow H i n t, paperSlow H i n s⟫_ℝ =
      slowMass H.h i *
        (binomTail H.h n * fastRate H.h n *
           (Real.exp (-slowRate H.h i*|s-t|)/slowRate H.h i) -
          binomTail H.h n * Real.exp (-fastRate H.h n*|s-t|)) := by
  unfold paperSlow
  rw [inner_slowVector_all (paper_rate_slow_pos H i) (paper_rate_gap H i n), paper_coupling_sq]
  have hs := paper_rate_slow_pos H i
  have hgap := paper_rate_gap H i n
  have hsq : 0 < fastRate H.h n ^ 2 - slowRate H.h i ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hgap hs.le two_ne_zero)
  field_simp [hs.ne', hsq.ne']

lemma summable_tail_exp (H : PositiveHurst) (u : ℝ) (hu : 0 ≤ u) :
    Summable (fun n ↦ binomTail H.h n * Real.exp (-fastRate H.h n*u)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (summable_binomTail H.h H.hhalf H.hone)
  · exact mul_nonneg (binomTail_pos_of_hurst H.h H.hhalf H.hone n).le (Real.exp_nonneg _)
  · refine mul_le_of_le_one_right (binomTail_pos_of_hurst H.h H.hhalf H.hone n).le ?_
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (paper_rate_fast_pos H n).le) hu)

theorem aggregateSlow_cov (H : PositiveHurst) (i : Bool) (t s : ℝ) :
    ⟪aggregateSlow H i t, aggregateSlow H i s⟫_ℝ =
      slowMass H.h i *
        ((H.h/2 + H.h*(1-H.h))*(Real.exp (-slowRate H.h i*|s-t|)/slowRate H.h i) -
          ∑' n, binomTail H.h n * Real.exp (-fastRate H.h n*|s-t|)) := by
  unfold aggregateSlow
  rw [block_inner_same]
  simp_rw [paperSlow_allLag]
  rw [tsum_mul_left,
    ((paper_summable_lambda H).mul_right _).tsum_sub (summable_tail_exp H _ (abs_nonneg _)),
    tsum_mul_right, exact_weighted_tail H.h H.hhalf H.hone]

theorem aggregateX_cov (H : PositiveHurst) (t s : ℝ) :
    ⟪aggregateX H t, aggregateX H s⟫_ℝ =
      (1/2 : ℝ)*Real.exp (-H.h*|s-t|) + H.h*Real.exp (-(1-H.h)*|s-t|) -
        ∑' n, binomTail H.h n * Real.exp (-fastRate H.h n*|s-t|) := by
  unfold aggregateX
  simp only [inner_add_left, inner_add_right]
  rw [show ⟪aggregateSlow H true t, aggregateSlow H false s⟫_ℝ = 0 from
    block_inner_other (by decide) _ _ _ _,
    show ⟪aggregateSlow H false t, aggregateSlow H true s⟫_ℝ = 0 from
    block_inner_other (by decide) _ _ _ _, add_zero, zero_add, aggregateSlow_cov, aggregateSlow_cov]
  have hH := H.hpos
  have ha := sub_pos.mpr H.hone
  have hL : 0 < H.h/2 + H.h*(1-H.h) := by positivity
  simp only [slowMass, slowRate, Bool.false_eq_true, if_true, if_false]
  field_simp [hH.ne', ha.ne', hL.ne']
  ring

#print axioms inner_residualVector
#print axioms aggregateFast_U_cov
#print axioms aggregateU_cov
#print axioms aggregateX_cov

end PositiveHurstFBM
