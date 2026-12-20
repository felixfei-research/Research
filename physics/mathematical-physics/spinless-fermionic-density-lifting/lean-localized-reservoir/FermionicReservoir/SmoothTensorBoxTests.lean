import FermionicReservoir.SmoothBoxTests
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Smooth tensor-box test detector for the transverse weak-axis coordinate

This builds the actual products of smooth interval tests and obtains all
box integrals by dominated convergence. A separate rational rectangle
pi-system theorem handles finite measure uniqueness.
-/

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace FermionicReservoir

variable {ι : Type*} [Fintype ι]

def openBox (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi univ fun i => Ioo (a i) (b i)

def closedBox (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi univ fun i => Icc (a i) (b i)

theorem openBox_measurableSet (a b : ι → ℝ) : MeasurableSet (openBox a b) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)

theorem closedBox_isCompact (a b : ι → ℝ) : IsCompact (closedBox a b) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem openBox_subset_closedBox (a b : ι → ℝ) : openBox a b ⊆ closedBox a b :=
  Set.pi_mono fun _ _ => Ioo_subset_Icc_self

noncomputable def smoothTensorBoxTest (a b : ι → ℝ) (n : ℕ) (x : ι → ℝ) : ℝ :=
  ∏ i, smoothIntervalTest (a i) (b i) n (x i)

theorem smoothTensorBoxTest_contDiff (a b : ι → ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothTensorBoxTest a b n) := by
  unfold smoothTensorBoxTest
  exact contDiff_prod (fun i _ => (smoothIntervalTest_contDiff (a i) (b i) n).comp
    (contDiff_apply ℝ ℝ i))

theorem smoothTensorBoxTest_nonneg (a b : ι → ℝ) (n : ℕ) (x : ι → ℝ) :
    0 ≤ smoothTensorBoxTest a b n x :=
  Finset.prod_nonneg (fun i _ => smoothIntervalTest_nonneg (a i) (b i) n (x i))

theorem smoothTensorBoxTest_le_one (a b : ι → ℝ) (n : ℕ) (x : ι → ℝ) :
    smoothTensorBoxTest a b n x ≤ 1 :=
  Finset.prod_le_one (fun i _ => smoothIntervalTest_nonneg (a i) (b i) n (x i))
    (fun i _ => smoothIntervalTest_le_one (a i) (b i) n (x i))

theorem smoothTensorBoxTest_eq_zero_of_notMem {a b x : ι → ℝ} (n : ℕ)
    (hx : x ∉ openBox a b) : smoothTensorBoxTest a b n x = 0 := by
  classical
  have h : ¬ (∀ i, x i ∈ Ioo (a i) (b i)) := by
    simpa only [openBox, Set.mem_univ_pi] using hx
  push_neg at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (smoothIntervalTest_eq_zero_of_notMem n hi)

theorem smoothTensorBoxTest_hasCompactSupport (a b : ι → ℝ) (n : ℕ) :
    HasCompactSupport (smoothTensorBoxTest a b n) := by
  apply HasCompactSupport.of_support_subset_isCompact (closedBox_isCompact a b)
  intro x hx
  apply openBox_subset_closedBox a b
  by_contra hn
  exact hx (smoothTensorBoxTest_eq_zero_of_notMem n hn)

theorem smoothTensorBoxTest_eventually_one {a b x : ι → ℝ} (hx : x ∈ openBox a b) :
    ∀ᶠ n : ℕ in atTop, smoothTensorBoxTest a b n x = 1 := by
  have ha : ∀ i, x i ∈ Ioo (a i) (b i) := Set.mem_univ_pi.mp hx
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, smoothIntervalTest (a i) (b i) n (x i) = 1 :=
    eventually_all.mpr (fun i => smoothIntervalTest_eventually_one (ha i))
  filter_upwards [h] with n hn
  simp only [smoothTensorBoxTest, hn, Finset.prod_const_one]

theorem integral_smoothTensorBoxTest_tendsto (a b : ι → ℝ) (F : (ι → ℝ) → ℝ)
    (hF : LocallyIntegrable F volume) :
    Tendsto (fun n : ℕ => ∫ x, smoothTensorBoxTest a b n x * F x) atTop
      (𝓝 (∫ x in openBox a b, F x)) := by
  rw [← integral_indicator (openBox_measurableSet a b)]
  let bound := (closedBox a b).indicator (fun x => ‖F x‖)
  apply tendsto_integral_of_dominated_convergence bound
  · intro n
    exact (smoothTensorBoxTest_contDiff a b n).continuous.aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · rw [integrable_indicator_iff (closedBox_isCompact a b).measurableSet]
    exact (hF.integrableOn_isCompact (closedBox_isCompact a b)).norm
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ closedBox a b
    · change ‖smoothTensorBoxTest a b n x * F x‖ ≤
        (closedBox a b).indicator (fun y => ‖F y‖) x
      rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs (smoothTensorBoxTest a b n x),
        abs_of_nonneg (smoothTensorBoxTest_nonneg a b n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (smoothTensorBoxTest_le_one a b n x)
    · have ho : x ∉ openBox a b := fun h => hx (openBox_subset_closedBox a b h)
      simp [bound, indicator_of_notMem hx, smoothTensorBoxTest_eq_zero_of_notMem n ho]
  · filter_upwards with x
    by_cases hx : x ∈ openBox a b
    · rw [indicator_of_mem hx]
      apply tendsto_const_nhds.congr'
      filter_upwards [smoothTensorBoxTest_eventually_one hx] with n hn
      simp [hn]
    · rw [indicator_of_notMem hx]
      simp only [smoothTensorBoxTest_eq_zero_of_notMem _ hx, zero_mul]
      exact tendsto_const_nhds

theorem openBox_integral_eq_zero_of_tensor_tests (F : (ι → ℝ) → ℝ)
    (hF : LocallyIntegrable F volume)
    (hTest : ∀ (a b : ι → ℝ) (n : ℕ),
      (∫ x, smoothTensorBoxTest a b n x * F x) = 0) (a b : ι → ℝ) :
    (∫ x in openBox a b, F x) = 0 := by
  have hlim := integral_smoothTensorBoxTest_tendsto a b F hF
  simp_rw [hTest a b] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private def rationalIntervals : Set (Set ℝ) :=
  ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) (b : ℝ)}

theorem measure_ext_rat_boxes {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b : ι → ℚ,
      μ (openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ))) =
      ν (openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ)))) : μ = ν := by
  let C : ι → Set (Set ℝ) := fun _ => rationalIntervals
  let P := (Set.pi univ '' Set.pi univ C)
  have hRect : ∀ i, (volume : Measure ℝ).FiniteSpanningSetsIn (C i) := fun _ =>
    Real.finiteSpanningSetsInIooRat volume
  let S := Measure.FiniteSpanningSetsIn.pi hRect
  have hS : μ.FiniteSpanningSetsIn P :=
    ⟨S.set, S.set_mem, fun n => measure_lt_top μ _, S.spanning⟩
  have hBorel (i : ι) : MeasurableSpace.generateFrom (C i) = borel ℝ :=
    Real.borel_eq_generateFrom_Ioo_rat.symm
  have hGen : (inferInstance : MeasurableSpace (ι → ℝ)) = MeasurableSpace.generateFrom P :=
    (generateFrom_eq_pi hBorel (fun i => (hRect i).isCountablySpanning)).symm
  have hPi (i : ι) : IsPiSystem (C i) := Real.isPiSystem_Ioo_rat
  refine hS.ext hGen (IsPiSystem.pi hPi) ?_
  rintro _ ⟨K, hK, rfl⟩
  have hK' : ∀ i, ∃ a b : ℚ, a < b ∧ K i = Ioo (a : ℝ) (b : ℝ) := by
    intro i
    have hi : ∃ a b : ℚ, ∃ (_ : a < b), K i = Ioo (a : ℝ) (b : ℝ) := by
      simpa only [C, rationalIntervals, mem_iUnion, mem_singleton_iff] using
        (Set.mem_univ_pi.mp hK) i
    obtain ⟨a, b, hab, hK⟩ := hi
    exact ⟨a, b, hab, hK⟩
  choose a b _ hK'' using hK'
  have hEq : K = fun i => Ioo (a i : ℝ) (b i : ℝ) := funext hK''
  rw [hEq]
  exact h a b

end FermionicReservoir
