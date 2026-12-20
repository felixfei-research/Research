import FBMAggregate
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Normed

/-! The actual whitened Gaussian state has a Hilbert–Schmidt cross-correlation
operator at every strictly positive lag. This is proved for the exact
two slow aggregates and every fast OU channel, before imposing the wall. -/

noncomputable section
set_option maxHeartbeats 700000
open Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev LatentCoordinate := Bool ⊕ Channel
abbrev LatentCoeff := lp (fun _ : LatentCoordinate ↦ ℝ) 2

def latentVector (H : PositiveHurst) (t : ℝ) : LatentCoordinate → WhiteChannels
  | .inl i => aggregateU H i t
  | .inr (i,n) => aggregateFast H i n t

theorem latent_orthonormal (H : PositiveHurst) (t : ℝ) : Orthonormal ℝ (latentVector H t) := by
  rw [orthonormal_iff_ite]
  intro a b
  rcases a with i | ⟨i,n⟩ <;> rcases b with j | ⟨j,m⟩
  · rw [show ⟪latentVector H t (.inl i), latentVector H t (.inl j)⟫_ℝ =
      if i = j then Real.exp (-slowRate H.h i * (t-t)) else 0 from aggregateU_cov H i j le_rfl]
    simp
  · change ⟪aggregateU H i t, aggregateFast H j m t⟫_ℝ = _
    simp [aggregateU_fast_zero_later H i j m le_rfl]
  · change ⟪aggregateFast H i n t, aggregateU H j t⟫_ℝ = _
    rw [real_inner_comm]
    simp [aggregateU_fast_zero_later H j i n le_rfl]
  · change ⟪aggregateFast H i n t, aggregateFast H j m t⟫_ℝ = _
    simp [aggregateFast_cov]

def stateFrame (H : PositiveHurst) (t : ℝ) : LatentCoeff →ₗᵢ[ℝ] WhiteChannels :=
  (latent_orthonormal H t).orthogonalFamily.linearIsometry

@[simp] theorem stateFrame_single (H : PositiveHurst) (t : ℝ) (i : LatentCoordinate) :
    stateFrame H t (lp.single 2 i (1 : ℝ)) = latentVector H t i := by
  simp [stateFrame, LinearIsometry.toSpanSingleton]

/-- Actual cross-correlation matrix, embedded as a bounded Hilbert-space operator. -/
def endpointCross (H : PositiveHurst) (s : ℝ) : LatentCoeff →L[ℝ] LatentCoeff :=
  (stateFrame H 0).toContinuousLinearMap.adjoint.comp (stateFrame H s).toContinuousLinearMap

def crossEntry (H : PositiveHurst) (s : ℝ) (i j : LatentCoordinate) : ℝ :=
  ⟪latentVector H 0 i, latentVector H s j⟫_ℝ

theorem endpointCross_matrix (H : PositiveHurst) (s : ℝ) (i j : LatentCoordinate) :
    ⟪lp.single 2 i (1 : ℝ), endpointCross H s (lp.single 2 j (1 : ℝ))⟫_ℝ =
      crossEntry H s i j := by
  unfold endpointCross crossEntry
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simp

def fastSlowBase (H : PositiveHurst) (i : Bool) (n : ℕ) : ℝ :=
  coupling H.h i n / (fastRate H.h n - slowRate H.h i)

def shiftedMixBase (H : PositiveHurst) (i : Bool) (n : ℕ) : ℝ :=
  (1/sigma H.h i) * (kappa H.h i n + fastSlowBase H i n)

def shiftedMix (H : PositiveHurst) (i : Bool) (n : ℕ) (s : ℝ) : ℝ :=
  shiftedMixBase H i n * (Real.exp (-slowRate H.h i*s) - Real.exp (-fastRate H.h n*s))

lemma fastSlowBase_nonneg (H : PositiveHurst) (i : Bool) (n : ℕ) :
    0 ≤ fastSlowBase H i n :=
  div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr (paper_rate_gap H i n)).le

lemma fastSlowBase_sq (H : PositiveHurst) (i : Bool) (n : ℕ) :
    fastSlowBase H i n ^ 2 = slowMass H.h i * binomTail H.h n *
      ((fastRate H.h n + slowRate H.h i)/(fastRate H.h n - slowRate H.h i)) := by
  unfold fastSlowBase
  rw [div_pow, paper_coupling_sq]
  field_simp [(sub_pos.mpr (paper_rate_gap H i n)).ne']
  ring

lemma rate_ratio_le (H : PositiveHurst) (i : Bool) (n : ℕ) :
    (fastRate H.h n + slowRate H.h i)/(fastRate H.h n - slowRate H.h i) ≤
      1 + (2*slowRate H.h i)/(fastRate H.h 0 - slowRate H.h i) := by
  have hd := sub_pos.mpr (paper_rate_gap H i n)
  have h0 := sub_pos.mpr (paper_rate_gap H i 0)
  have ht : fastRate H.h 0 - slowRate H.h i ≤ fastRate H.h n - slowRate H.h i := by
    simp only [fastRate, Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : (fastRate H.h n + slowRate H.h i)/(fastRate H.h n - slowRate H.h i) =
      1 + (2*slowRate H.h i)/(fastRate H.h n - slowRate H.h i) := by
    field_simp [hd.ne']
    ring
  rw [he]
  exact add_le_add_left (div_le_div_of_nonneg_left
    (mul_nonneg zero_le_two (paper_rate_slow_pos H i).le) h0 ht) 1

theorem summable_fastSlowBase_sq (H : PositiveHurst) (i : Bool) :
    Summable (fun n ↦ fastSlowBase H i n ^ 2) := by
  let C := slowMass H.h i *
    (1 + (2*slowRate H.h i)/(fastRate H.h 0 - slowRate H.h i))
  have hmajor : Summable (fun n ↦ C * binomTail H.h n) :=
    (summable_binomTail H.h H.hhalf H.hone).mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hmajor
  rw [fastSlowBase_sq]
  have hM := paper_slowMass_pos H i
  have hb := binomTail_pos_of_hurst H.h H.hhalf H.hone n
  calc
    _ ≤ (slowMass H.h i * binomTail H.h n) *
        (1 + (2*slowRate H.h i)/(fastRate H.h 0 - slowRate H.h i)) :=
      mul_le_mul_of_nonneg_left (rate_ratio_le H i n) (mul_nonneg hM.le hb.le)
    _ = C * binomTail H.h n := by unfold C; ring

theorem summable_shiftedMixBase_sq (H : PositiveHurst) (i : Bool) :
    Summable (fun n ↦ shiftedMixBase H i n ^ 2) := by
  have hs := paper_sigma_pos H i
  have hmajor : Summable (fun n ↦ (2/sigma H.h i)^2 * fastSlowBase H i n^2) :=
    (summable_fastSlowBase_sq H i).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hmajor
  have hb : 0 ≤ coupling H.h i n := Real.sqrt_nonneg _
  have hr := paper_rate_slow_pos H i
  have hf := paper_rate_fast_pos H n
  have hB := fastSlowBase_nonneg H i n
  have hK : kappa H.h i n ≤ fastSlowBase H i n := by
    unfold kappa fastSlowBase
    exact div_le_div_of_nonneg_left hb (sub_pos.mpr (paper_rate_gap H i n)) (by linarith)
  have hk0 : 0 ≤ kappa H.h i n := div_nonneg hb (add_pos hr hf).le
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (one_div_nonneg.mpr hs.le) (add_nonneg hk0 hB))
  have hc : (2/sigma H.h i) * fastSlowBase H i n =
      (1/sigma H.h i) * (fastSlowBase H i n + fastSlowBase H i n) := by ring
  rw [hc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hK _) (one_div_nonneg.mpr hs.le)

lemma mix_gap_le (H : PositiveHurst) (i : Bool) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Real.exp (-slowRate H.h i*s) - Real.exp (-fastRate H.h n*s) ∧
      Real.exp (-slowRate H.h i*s) - Real.exp (-fastRate H.h n*s) ≤ 1 := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (paper_rate_gap H i n).le) hs
  · exact (sub_le_self _ (Real.exp_nonneg _)).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (paper_rate_slow_pos H i).le) hs))

theorem summable_shiftedMix_sq (H : PositiveHurst) (i : Bool) {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun n ↦ shiftedMix H i n s ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) (summable_shiftedMixBase_sq H i)
  obtain ⟨h0,h1⟩ := mix_gap_le H i n hs
  unfold shiftedMix
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ h0 h1 2)

theorem summable_fast_diagonal_sq (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Summable (fun n ↦ Real.exp (-fastRate H.h n*s)^2) := by
  have hnorm : ‖Real.exp (-2*s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    linarith
  have he (n : ℕ) :
      Real.exp (-fastRate H.h n*s)^2 =
        Real.exp (-2*(2-H.h)*s) * Real.exp (-2*s)^n := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_ofNat]
    congr 1
    unfold fastRate
    ring
  simp_rw [he]
  exact (summable_geometric_of_norm_lt_one hnorm).mul_left _

lemma cross_from_fast_to_slow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (i : Bool) (n : ℕ) :
    (fun j : Bool ↦ (crossEntry H s (.inr (i,n)) (.inl j))^2) =
      fun j : Bool ↦ if j = i then (shiftedMix H i n s)^2 else 0 := by
  funext j
  change (⟪aggregateFast H i n 0, aggregateU H j s⟫_ℝ)^2 = _
  rw [aggregateFast_U_cov H i j n hs]
  by_cases hij : j = i
  · subst j
    simp [shiftedMix, shiftedMixBase, fastSlowBase, mul_assoc]
  · simp [hij, Ne.symm hij]

lemma cross_from_fast_to_fast (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (k : Channel) :
    (fun j : Channel ↦ (crossEntry H s (.inr k) (.inr j))^2) =
      fun j : Channel ↦ if j = k then (Real.exp (-fastRate H.h k.2*s))^2 else 0 := by
  rcases k with ⟨i,n⟩
  funext k
  rcases k with ⟨j,m⟩
  change (⟪aggregateFast H i n 0, aggregateFast H j m s⟫_ℝ)^2 = _
  rw [aggregateFast_cov]
  by_cases h : (j,m) = (i,n)
  · simp [h, abs_of_nonneg hs]
  · simp [h, Ne.symm h]

lemma summable_crossRow (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (k : LatentCoordinate) :
    Summable (fun j ↦ (crossEntry H s k j)^2) := by
  have hA : Summable (fun j : Bool ↦ (crossEntry H s k (.inl j))^2) :=
    summable_of_finite_support (Set.toFinite _)
  have hB : Summable (fun j : Channel ↦ (crossEntry H s k (.inr j))^2) := by
    rcases k with i | k
    · have hf (j : Channel) : (crossEntry H s (.inl i) (.inr j))^2 = 0 := by
        rcases j with ⟨b,n⟩
        change (⟪aggregateU H i 0, aggregateFast H b n s⟫_ℝ)^2 = 0
        simp [aggregateU_fast_zero_later H i b n hs]
      simp_rw [hf]
      exact (summable_zero : Summable (fun _ : Channel ↦ (0 : ℝ)))
    · rw [cross_from_fast_to_fast H hs k]
      exact (hasSum_ite_eq _ _).summable
  let f : LatentCoordinate → ℝ := fun j ↦ (crossEntry H s k j)^2
  exact (HasSum.sum (f := f) hA.hasSum hB.hasSum).summable

lemma crossRow_fast_sum (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s) (k : Channel) :
    (∑' j, (crossEntry H s (.inr k) j)^2) =
      (shiftedMix H k.1 k.2 s)^2 + (Real.exp (-fastRate H.h k.2*s))^2 := by
  have hA : Summable (fun j : Bool ↦ (crossEntry H s (.inr k) (.inl j))^2) :=
    summable_of_finite_support (Set.toFinite _)
  have hB : Summable (fun j : Channel ↦ (crossEntry H s (.inr k) (.inr j))^2) := by
    rw [cross_from_fast_to_fast H hs k]
    exact (hasSum_ite_eq _ _).summable
  let f : LatentCoordinate → ℝ := fun j ↦ (crossEntry H s (.inr k) j)^2
  change (∑' j, f j) = _
  rw [Summable.tsum_sum (f := f) hA hB]
  change (∑' j : Bool, (crossEntry H s (.inr k) (.inl j))^2) +
    (∑' j : Channel, (crossEntry H s (.inr k) (.inr j))^2) = _
  rw [cross_from_fast_to_fast H hs k]
  rcases k with ⟨i,n⟩
  rw [cross_from_fast_to_slow H hs i n, tsum_ite_eq, tsum_ite_eq]

theorem crossEntry_hilbertSchmidt (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Summable (fun p : LatentCoordinate × LatentCoordinate ↦ (crossEntry H s p.1 p.2)^2) := by
  refine (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2 ⟨summable_crossRow H hs.le, ?_⟩
  have hA : Summable (fun k : Bool ↦ ∑' j, (crossEntry H s (.inl k) j)^2) :=
    summable_of_finite_support (Set.toFinite _)
  have hB : Summable (fun k : Channel ↦ ∑' j, (crossEntry H s (.inr k) j)^2) := by
    simp_rw [crossRow_fast_sum H hs.le]
    refine (summable_prod_of_nonneg (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).2
      ⟨fun i ↦ (summable_shiftedMix_sq H i hs.le).add (summable_fast_diagonal_sq H hs), ?_⟩
    exact summable_of_finite_support (Set.toFinite _)
  let f : LatentCoordinate → ℝ := fun k ↦ ∑' j, (crossEntry H s k j)^2
  exact (HasSum.sum (f := f) hA.hasSum hB.hasSum).summable

theorem endpointCross_hilbertSchmidt (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Summable (fun p : LatentCoordinate × LatentCoordinate ↦
      (⟪lp.single 2 p.1 (1 : ℝ), endpointCross H s (lp.single 2 p.2 (1 : ℝ))⟫_ℝ)^2) := by
  simp_rw [endpointCross_matrix]
  exact crossEntry_hilbertSchmidt H hs

#print axioms endpointCross_matrix
#print axioms endpointCross_hilbertSchmidt

end PositiveHurstFBM
