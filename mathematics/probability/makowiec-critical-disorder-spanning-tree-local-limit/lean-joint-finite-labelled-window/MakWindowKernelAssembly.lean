import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MakProbabilityTransfer
import MakAllMarkedTests

open Filter MeasureTheory Finset
open scoped Topology ENNReal
namespace MakWindow
variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem abs_pattern_le (A B : Finset I) (K : I → I → ℝ)
    (h : ∀ S : Finset I, |minor S K|≤1) :
    |patternWeight A B K| ≤ (B.powerset.card:ℝ) := by
  unfold patternWeight
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (S : Finset I) : |(-1:ℝ)^S.card * minor (A∪S) K| ≤ 1 := by
    rw [abs_mul,abs_pow]
    simp [h]
  calc
    _ ≤ ∑ S∈B.powerset, (1:ℝ) := sum_le_sum (fun _ _ => hh _)
    _ = _ := by simp

/-- Joint bounded tests from actual conditional transfer-current laws, two
levels of approximation, and unmarked test convergence. Neither convergence
of true transfer kernels nor convergence/coupling of tree marks is assumed. -/
theorem mark_pattern_after_two_removals
    (K : ℕ → Ω → I → I → ℝ) (Kε : ℕ → ℕ → Ω → I → I → ℝ) (KL : Ω → I → I → ℝ)
    (KLε : ℕ → Ω → I → I → ℝ)
    (Q : ℕ → ℕ → ℕ → Ω → I → I → ℝ)
    (QL : ℕ → ℕ → Ω → I → I → ℝ)
    (hLocal : ∀ k m, TendstoInMeasure μ (Q k m) atTop (QL k m))
    (hDel : ∀ k, ∀ t > (0:ℝ), ∀ δ > (0:ENNReal), ∃ m,
      μ {ω | t ≤ dist (QL k m ω) (KLε k ω)} ≤ δ ∧
      ∀ᶠ n in atTop, μ {ω | t ≤ dist (Kε k n ω) (Q k m n ω)} ≤ δ)
    (hReg : ∀ t > (0:ℝ), ∀ δ > (0:ENNReal), ∃ k,
      μ {ω | t ≤ dist (KLε k ω) (KL ω)} ≤ δ ∧
      ∀ᶠ n in atTop, μ {ω | t ≤ dist (K n ω) (Kε k n ω)} ≤ δ)
    (g : ℕ → Ω → I → Bool) (g₀ : Ω → I → Bool)
    (env : ℕ → MeasurableSpace Ω) (env₀ : MeasurableSpace Ω)
    (he : ∀ n,env n≤mΩ) (he₀ : env₀≤mΩ)
    (hmark : ∀ n i, @Measurable Ω Bool mΩ inferInstance (fun ω => g n ω i))
    (hmark₀ : ∀ i, @Measurable Ω Bool mΩ inferInstance (fun ω => g₀ ω i))
    (hG : ∀ n, @HasConditionalTransfer I _ Ω mΩ μ (g n) (K n) (env n))
    (hG₀ : @HasConditionalTransfer I _ Ω mΩ μ g₀ KL env₀)
    (hKMeas : ∀ n, @AEStronglyMeasurable Ω (I → I → ℝ) _ mΩ mΩ (K n) μ)
    (hKi : ∀ n A, Integrable (fun ω => minor A (K n ω)) μ)
    (hKi₀ : ∀ A, Integrable (fun ω => minor A (KL ω)) μ)
    (hKb : ∀ n A, ∀ᵐ ω ∂μ, |minor A (K n ω)|≤1)
    (hKb₀ : ∀ A, ∀ᵐ ω ∂μ, |minor A (KL ω)|≤1)
    (f : ℕ → Ω → ℝ) (f₀ : Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (hF : ∀ n, @Measurable Ω ℝ (env n) inferInstance (f n))
    (hF₀ : @Measurable Ω ℝ env₀ inferInstance f₀)
    (hB : ∀ n ω, |f n ω|≤C) (hB₀ : ∀ ω, |f₀ ω|≤C)
    (hTf : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω)))
    (S T : Finset I) :
    Tendsto (fun n => ∫ ω,f n ω * oneIf (includes (g n) S ω ∧ absent (g n) T ω) ∂μ)
      atTop (𝓝 (∫ ω, f₀ ω * oneIf (includes g₀ S ω ∧ absent g₀ T ω) ∂μ)) := by
  have hf (n) := @transfer_gives_exact_pattern I _ Ω mΩ μ _ _ (g n) (K n) (hmark n)
    (env n) (he n) (hG n) (hKi n) (hKb n) S T (f n) (hF n) ⟨C,hB n⟩
  have hf₀ := @transfer_gives_exact_pattern I _ Ω mΩ μ _ _ g₀ KL hmark₀
    env₀ he₀ hG₀ hKi₀ hKb₀ S T f₀ hF₀ ⟨C,hB₀⟩
  simp_rw [hf,hf₀]
  have hFm (n) : @Measurable Ω ℝ mΩ inferInstance (f n) := (hF n).mono (he n) le_rfl
  refine @joint_pattern_moment_limit Ω I _ _ mΩ μ _ K KL hKMeas ?_ f f₀
     (fun n => (hFm n).aestronglyMeasurable)
     hTf S T C (T.powerset.card:ℝ) hC (fun n => Eventually.of_forall (hB n)) ?_
  · exact @measure_together Ω (I → I → ℝ) mΩ _ μ K KL Kε KLε
      (fun k => @measure_together Ω (I → I → ℝ) mΩ _ μ (Kε k) (KLε k) (Q k) (QL k) (hLocal k) (hDel k)) hReg
  · intro n
    have h := (ae_all_iff.mpr (hKb n))
    filter_upwards [h] with ω hω
    exact abs_pattern_le S T _ hω
end MakWindow
