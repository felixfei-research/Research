import WaveGaussianTilt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Continuous
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace CriticalWave

/-- Wick's exponential vector expansion and the degree-orthogonal Wiener
isometry give the actual pairing with a fixed finite chaos component. -/
theorem wick_finite_isometry_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F H : ℕ→E} {Z : E} {c : ℕ→ℝ}
    (hExp : HasSum (fun n => ((n.factorial:ℝ)⁻¹) • H n) Z)
    (hOrth : ∀ n m, inner ℝ (F n) (H m)=if n=m then (n.factorial:ℝ)*c n else 0) (n : ℕ) :
    inner ℝ (F n) Z=c n := by
  have hh := (innerSL ℝ (F n)).hasSum hExp
  change HasSum (fun m => inner ℝ (F n) (((m.factorial:ℝ)⁻¹) • H m)) (inner ℝ (F n) Z) at hh
  have he : (fun m => inner ℝ (F n) (((m.factorial:ℝ)⁻¹) • H m)) =
      fun m => if m=n then c n else 0 := by
    funext m
    rw [inner_smul_right,hOrth]
    by_cases h : m=n
    · subst m
      have hf : (n.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero n)
      simp [← mul_assoc,hf]
    · simp [h,Ne.symm h]
  rw [he] at hh
  exact hh.unique (hasSum_ite_eq n (c n))

theorem actual_truncation_pairing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ→Ω→ℝ} {Z : Ω→ℝ} {F H : ℕ→Lp ℝ 2 μ} {expVector : Lp ℝ 2 μ}
    {c : ℕ→ℝ} (hExp : HasSum (fun n => ((n.factorial:ℝ)⁻¹) • H n) expVector)
    (hOrth : ∀ n m, inner ℝ (F n) (H m)=if n=m then (n.factorial:ℝ)*c n else 0)
    (hZ : (expVector : Ω→ℝ) =ᵐ[μ] Z)
    (hU : ∀ N, ((∑ n ∈ Finset.range (N+1),F n : Lp ℝ 2 μ) : Ω→ℝ) =ᵐ[μ] u N) (N : ℕ) :
    (∫ ω,u N ω*Z ω ∂μ)=∑ n ∈ Finset.range (N+1),c n := by
  let f : Lp ℝ 2 μ := ∑ n ∈ Finset.range (N+1),F n
  have h : (∫ ω,u N ω*Z ω ∂μ) = inner ℝ f expVector := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU N,hZ] with ω hω hz
    change f ω=u N ω at hω
    rw [hω,hz]
    exact mul_comm _ _
  rw [h]
  unfold f
  rw [sum_inner]
  simp only [wick_finite_isometry_pair hExp hOrth]

end CriticalWave
