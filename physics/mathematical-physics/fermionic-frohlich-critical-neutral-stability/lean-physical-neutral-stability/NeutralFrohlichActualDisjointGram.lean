import NeutralFrohlichActualRadiusAbsorption
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The actual moving-ball support separation and block-smearing estimate
in §4 of the neutral fermionic Fröhlich paper. The smearing is a genuine
Bochner integral of a real scalar coefficient times a Hilbert/Fock-valued
square-integrable function, not a scalar inequality assumed as a Gram bound.
The profiles and their scale estimates remain analytical inputs. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace NeutralFrohlichGram

theorem actual_radius_le_quarter_dist {ι X : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] [MetricSpace X] (x : ι → X)
    (c0 α : ℝ) {i j : ι} (hij : i ≠ j) :
    NeutralFrohlichSplit.localRadius c0 α
      (NeutralFrohlichSplit.nearestSeparation x i) ≤ dist (x i) (x j)/4 := by
  have hn : NeutralFrohlichSplit.nearestSeparation x i ≤ dist (x i) (x j) := by
    unfold NeutralFrohlichSplit.nearestSeparation
    exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
  unfold NeutralFrohlichSplit.localRadius
  exact le_trans (min_le_right _ _) (div_le_div_of_nonneg_right hn (by norm_num))

theorem actual_moving_balls_pairwise_disjoint {ι X : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] [MetricSpace X] (x : ι → X) (c0 α : ℝ) :
    Pairwise (fun i j => Disjoint
      (Metric.ball (x i) (NeutralFrohlichSplit.localRadius c0 α
        (NeutralFrohlichSplit.nearestSeparation x i)))
      (Metric.ball (x j) (NeutralFrohlichSplit.localRadius c0 α
        (NeutralFrohlichSplit.nearestSeparation x j)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  have h1 := actual_radius_le_quarter_dist x c0 α hij
  have h2 := actual_radius_le_quarter_dist x c0 α hij.symm
  have ht := dist_triangle (x i) z (x j)
  rw [Metric.mem_ball, dist_comm z (x i)] at hi
  rw [Metric.mem_ball] at hj
  rw [dist_comm (x j) (x i)] at h2
  have hd : 0 ≤ dist (x i) (x j) := dist_nonneg
  linarith

section Smearing
variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual vector-valued Cauchy–Schwarz after restriction to a ball. -/
theorem real_smul_integral_sq_le (μ : Measure Y) (h : Y → ℝ) (g : Y → E)
    (hh : MemLp h 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ y, h y • g y ∂μ‖ ^ 2 ≤
      (∫ y, ‖h y‖ ^ 2 ∂μ) * (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hh' : MemLp (fun y => ‖h y‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hh.norm
  have hg' : MemLp (fun y => ‖g y‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hg.norm
  have hh0 : 0 ≤ᵐ[μ] (fun y => ‖h y‖) := Filter.Eventually.of_forall fun y => norm_nonneg _
  have hg0 : 0 ≤ᵐ[μ] (fun y => ‖g y‖) := Filter.Eventually.of_forall fun y => norm_nonneg _
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hholder hh0 hg0 hh' hg'
  have hn : ‖∫ y, h y • g y ∂μ‖ ≤ ∫ y, ‖h y‖ * ‖g y‖ ∂μ := by
    simpa only [norm_smul] using norm_integral_le_integral_norm (μ := μ) (fun y => h y • g y)
  have hcs' : (∫ y, ‖h y‖ * ‖g y‖ ∂μ) ≤
      √(∫ y, ‖h y‖ ^ 2 ∂μ) * √(∫ y, ‖g y‖ ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have ht : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => by
      exact Real.rpow_natCast x 2
    simpa only [ht] using hcs
  have H : 0 ≤ ∫ y, ‖h y‖ ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
  have G : 0 ≤ ∫ y, ‖g y‖ ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
  have hs := pow_le_pow_left₀ (norm_nonneg _) (le_trans hn hcs') 2
  rwa [mul_pow, Real.sq_sqrt H, Real.sq_sqrt G] at hs

/-- Restriction does not alter a supported smearing. Each local vector bound
uses the restricted energy, not the full energy of g again. -/
theorem supported_smul_integral_sq_le (μ : Measure Y) (s : Set Y)
    (hs : MeasurableSet s) (h : Y → ℝ) (g : Y → E)
    (hzero : ∀ y ∉ s, h y = 0) (hh : MemLp h 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ y, h y • g y ∂μ‖ ^ 2 ≤
      (∫ y, ‖h y‖ ^ 2 ∂μ) * (∫ y in s, ‖g y‖ ^ 2 ∂μ) := by
  have heq : (∫ y, h y • g y ∂μ) = ∫ y in s, h y • g y ∂μ := by
    rw [← integral_indicator hs]
    congr 1
    funext y
    by_cases hy : y ∈ s
    · simp [hy]
    · simp [hy, hzero y hy]
  rw [heq]
  have hb := real_smul_integral_sq_le (μ.restrict s) h g
    (hh.mono_measure Measure.restrict_le_self) (hg.mono_measure Measure.restrict_le_self)
  have hh2 : Integrable (fun y => ‖h y‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.1).mp hh
  have hle := setIntegral_le_integral (s := s) hh2
    (Filter.Eventually.of_forall fun y => sq_nonneg ‖h y‖)
  exact hb.trans (mul_le_mul_of_nonneg_right hle (integral_nonneg fun y => sq_nonneg _))

/-- Uniform disjoint-block Gram estimate, on actual functions with physical
measure. In §4 g(y)=(a(y)+√α L(y))Ψ_X, h are the three real components
for each labelled ball, and the supplied block trace bound is C R_*. -/
theorem actual_disjoint_block_gram_bound {ι : Type*} [Fintype ι]
    (μ : Measure Y) (s : ι → Set Y)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → Y → ℝ) (g : Y → E)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 μ) (hg : MemLp g 2 μ)
    (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ i, ∑ l, (∫ y, ‖h i l y‖ ^ 2 ∂μ) ≤ C) :
    (∑ i, ∑ l, ‖∫ y, h i l y • g y ∂μ‖ ^ 2) ≤
      C * (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  have hg2 : Integrable (fun y => ‖g y‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.1).mp hg
  have hLoc : ∀ i, (∑ l, ‖∫ y, h i l y • g y ∂μ‖ ^ 2) ≤
      C * (∫ y in s i, ‖g y‖ ^ 2 ∂μ) := by
    intro i
    calc
      _ ≤ ∑ l, (∫ y, ‖h i l y‖ ^ 2 ∂μ) *
          (∫ y in s i, ‖g y‖ ^ 2 ∂μ) :=
        Finset.sum_le_sum fun l _ => supported_smul_integral_sq_le μ (s i) (hs i)
          (h i l) g (fun y hy => hzero i l y hy) (hh i l) hg
      _ = (∑ l, (∫ y, ‖h i l y‖ ^ 2 ∂μ)) *
          (∫ y in s i, ‖g y‖ ^ 2 ∂μ) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (htrace i) (integral_nonneg fun y => sq_nonneg _)
  calc
    _ ≤ ∑ i, C * (∫ y in s i, ‖g y‖ ^ 2 ∂μ) := Finset.sum_le_sum fun i _ => hLoc i
    _ = C * (∑ i, ∫ y in s i, ‖g y‖ ^ 2 ∂μ) := by rw [Finset.mul_sum]
    _ = C * (∫ y in ⋃ i, s i, ‖g y‖ ^ 2 ∂μ) := by
      rw [integral_iUnion_fintype hs hd (fun i => hg2.integrableOn)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hg2 (Filter.Eventually.of_forall fun y => sq_nonneg ‖g y‖)) hC

end Smearing
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_radius_le_quarter_dist
#print axioms NeutralFrohlichGram.actual_moving_balls_pairwise_disjoint
#print axioms NeutralFrohlichGram.real_smul_integral_sq_le
#print axioms NeutralFrohlichGram.supported_smul_integral_sq_le
#print axioms NeutralFrohlichGram.actual_disjoint_block_gram_bound

