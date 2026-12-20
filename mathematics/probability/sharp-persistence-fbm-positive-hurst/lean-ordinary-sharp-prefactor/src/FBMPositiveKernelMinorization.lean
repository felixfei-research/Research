import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Exact positive-kernel minorization step of ordinary positive-Hurst fBM
§5. Apply this with the actual stationary endpoint law restricted to
the genuine negative observation domain D and the actual killed density.
Only the D×D a.e. positivity is needed, not a pointwise global lower bound.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace PositiveHurstFBM

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] [NeZero m]

private theorem realMeasure_eventually_gt_of_monotone_full
    (S : ℕ → Set X) (hS : Monotone S)
    (hFull : ∀ᵐ x ∂m, x ∈ ⋃ n, S n) {a : ℝ} (ha : a < m.real univ) :
    ∃ n, a < m.real (S n) := by
  have hUnion : m (⋃ n, S n) = m univ :=
    measure_congr (eventuallyEq_univ.mpr hFull)
  have hM : Tendsto (fun n ↦ m (S n)) atTop (𝓝 (m univ)) := by
    simpa only [Function.comp_def,hUnion] using
      (tendsto_measure_iUnion_atTop (μ := m) hS)
  exact ((ENNReal.tendsto_toReal (measure_ne_top m univ)).comp hM |>.eventually
    (lt_mem_nhds ha)).exists

theorem positiveKernel_section_minorization
    {k : X × X → ℝ} (hk : Measurable k)
    (h0 : ∀ z, 0 ≤ k z) (hi : Integrable k (m.prod m))
    (hp : ∀ᵐ z ∂m.prod m, 0 < k z) :
    ∃ (A : Set X) (c : ℝ), MeasurableSet A ∧ 0 < m.real A ∧ 0 < c ∧
      (∀ᵐ x ∂m, A.indicator (fun _ ↦ c) x ≤ ∫ y in A, k (x,y) ∂m) := by
  let M := m.real univ
  have hM : 0 < M := measureReal_univ_pos
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B (n : ℕ) (x : X) : Set X := {y | e n ≤ k (x,y)}
  let A (n : ℕ) : Set X := {x | 3*M/4 < m.real (B n x)}
  have he (n : ℕ) : 0 < e n := one_div_pos.mpr (by positivity)
  have heAnti : Antitone e := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hB (x : X) : Monotone (fun n ↦ B n x) :=
    fun i j hij _ hy ↦ (heAnti hij).trans hy
  have hBm (n : ℕ) (x : X) : MeasurableSet (B n x) :=
    measurableSet_le measurable_const (hk.comp (measurable_const.prodMk measurable_id))
  have hA : Monotone A := by
    intro i j hij x hx
    exact (show 3*M/4 < m.real (B i x) from hx).trans_le (measureReal_mono (hB x hij))
  have hAm (n : ℕ) : MeasurableSet (A n) := by
    have hm : Measurable (fun x ↦ m.real (B n x)) :=
      (measurable_measure_prodMk_left (ν := m) (s := {z | e n ≤ k z})
        (measurableSet_le measurable_const hk)).ennreal_toReal
    exact measurableSet_lt measurable_const hm
  have hAFull : ∀ᵐ x ∂m, x ∈ ⋃ n, A n := by
    filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
    have hBFull : ∀ᵐ y ∂m, y ∈ ⋃ n, B n x := by
      filter_upwards [hx] with y hy
      obtain ⟨n,hn⟩ :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hy)).exists
      exact mem_iUnion.mpr ⟨n,hn.le⟩
    obtain ⟨n,hn⟩ := realMeasure_eventually_gt_of_monotone_full m (fun n ↦ B n x)
      (hB x) hBFull (show 3*M/4 < M by linarith)
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨n,hn⟩ := realMeasure_eventually_gt_of_monotone_full m A hA hAFull
    (show 3*M/4 < M by linarith)
  let c := e n*(M/2)
  refine ⟨A n,c,hAm n,by linarith [hM],mul_pos (he n) (by positivity),?_⟩
  filter_upwards [hi.prod_right_ae] with x hx
  by_cases hAx : x ∈ A n
  · rw [Set.indicator_of_mem hAx]
    have hBx : 3*M/4 < m.real (B n x) := hAx
    have hSum := measureReal_union_add_inter (μ := m) (s := A n) (hBm n x)
    have hUp : m.real (A n ∪ B n x) ≤ M := measureReal_mono (subset_univ _)
    have hInt : M/2 ≤ m.real (A n ∩ B n x) := by linarith
    let C := A n ∩ B n x
    have hCm : MeasurableSet C := (hAm n).inter (hBm n x)
    calc
      c ≤ m.real C*e n := by
        dsimp [c,C]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hInt (he n).le
      _ = ∫ y in C, e n ∂m := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ y in C, k (x,y) ∂m := by
        exact setIntegral_mono_on integrableOn_const hx.integrableOn hCm
          (fun y hy ↦ hy.2)
      _ ≤ ∫ y in A n, k (x,y) ∂m :=
        setIntegral_mono_set hx.integrableOn (ae_of_all _ (fun y ↦ h0 (x,y)))
          (Eventually.of_forall (fun _ hy ↦ hy.1))
  · rw [Set.indicator_of_notMem hAx]
    exact integral_nonneg (fun y ↦ h0 (x,y))

#print axioms positiveKernel_section_minorization

end PositiveHurstFBM
