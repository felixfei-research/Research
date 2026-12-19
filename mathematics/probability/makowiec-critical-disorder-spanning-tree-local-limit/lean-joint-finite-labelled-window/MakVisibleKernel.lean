import MakWindowProbability
import MakProjectionError
import Mathlib.Topology.MetricSpace.Pseudo.Pi

open MeasureTheory Finset Set
open scoped ENNReal
namespace MakWindow

variable {Ω V I : Type*} [MeasurableSpace Ω] [DecidableEq V] [Fintype I]

/-- If every observed edge has one endpoint inside the actual window, a
positive resolvent error on the whole observed matrix is controlled by the
same incident error at these vertices. No unconditional entry convergence. -/
theorem visible_kernel_error_le
    (A B : I → I → ℝ) (t : ℝ) (ht : 0<t)
    (hCS : ∀ i j, (A i j-B i j)^2 ≤ (A i i-B i i)*(A j j-B j j))
    (hD0 : ∀ i, 0 ≤ A i i-B i i)
    (hD : ∀ i, A i i-B i i < t) :
    dist A B < t := by
  apply (dist_pi_lt_iff ht).mpr
  intro i
  apply (dist_pi_lt_iff ht).mpr
  intro j
  rw [Real.dist_eq]
  have hh : (A i i-B i i)*(A j j-B j j) < t*t :=
    (mul_le_mul_of_nonneg_right (hD i).le (hD0 j)).trans_lt
      (mul_lt_mul_of_pos_left (hD j) ht)
  nlinarith [hCS i j, sq_abs (A i j-B i j), abs_nonneg (A i j-B i j)]

theorem visible_kernel_prob_le (μ : Measure Ω)
    (K K' : Ω → I → I → ℝ) (B : Ω → V → Finset V) (root : Ω → V)
    (endpoint : Ω → I → V) (error : Ω → V → ℝ≥0∞)
    (hB : ∀ ω i, endpoint ω i∈B ω (root ω))
    (hCS : ∀ ω i j, (K ω i j-K' ω i j)^2 ≤
      (K ω i i-K' ω i i)*(K ω j j-K' ω j j))
    (hDiag : ∀ ω i, 0 ≤ K ω i i-K' ω i i)
    (hInc : ∀ ω i, ENNReal.ofReal (K ω i i-K' ω i i) ≤ error ω (endpoint ω i))
    (t : ℝ) (ht : 0<t) :
    μ {ω | t ≤ dist (K ω) (K' ω)} ≤
      μ {ω | ∃ y∈B ω (root ω), ENNReal.ofReal t ≤ error ω y} := by
  apply measure_mono
  intro ω hω
  by_contra h
  change ¬ (∃ y ∈ B ω (root ω), ENNReal.ofReal t ≤ error ω y) at h
  push_neg at h
  have hD (i : I) : K ω i i-K' ω i i<t :=
    (ENNReal.ofReal_lt_ofReal_iff ht).mp ((hInc ω i).trans_lt (h _ (hB ω i)))
  exact (not_lt_of_ge hω) (visible_kernel_error_le _ _ _ ht (hCS ω) (hDiag ω) hD)

theorem visible_kernel_mtp_bound (μ : Measure Ω)
    (K K' : Ω → I → I → ℝ) (B B₂ : Ω → V → Finset V) (root : Ω → V)
    (endpoint : Ω → I → V) (error : Ω → V → ℝ≥0∞)
    (hSym : ∀ ω x y, y∈B ω x → x∈B ω y)
    (hIncl : ∀ ω x y, y∈B ω x → B ω y ⊆ B₂ ω x)
    (hB : ∀ ω i, endpoint ω i∈B ω (root ω))
    (hCS : ∀ ω i j, (K ω i j-K' ω i j)^2 ≤
      (K ω i i-K' ω i i)*(K ω j j-K' ω j j))
    (hDiag : ∀ ω i, 0 ≤ K ω i i-K' ω i i)
    (hInc : ∀ ω i, ENNReal.ofReal (K ω i i-K' ω i i) ≤ error ω (endpoint ω i))
    (t : ℝ) (ht : 0<t) (M : ℕ)
    (hm : Measurable (fun ω => error ω (root ω)))
    (hmeas : MeasurableSet {ω | (B₂ ω (root ω)).card≤M ∧
      ∃ y∈B ω (root ω), ENNReal.ofReal t ≤ error ω y})
    (hMTP :
      (∫⁻ ω, ∑' j, windowBadMass B B₂ (fun ω v => ENNReal.ofReal t ≤ error ω v) M ω (root ω) j ∂μ) =
      ∫⁻ ω, ∑' i, windowBadMass B B₂ (fun ω v => ENNReal.ofReal t ≤ error ω v) M ω i (root ω) ∂μ) :
    μ {ω | t ≤ dist (K ω) (K' ω)} ≤
      μ {ω | M < (B₂ ω (root ω)).card} +
        (M : ℝ≥0∞)*((∫⁻ ω, error ω (root ω) ∂μ)/ENNReal.ofReal t) :=
  (visible_kernel_prob_le μ K K' B root endpoint error hB hCS hDiag hInc t ht).trans
    (rooted_window_bad_probability μ root B B₂ hSym hIncl error _ (ENNReal.ofReal_pos.mpr ht).ne'
      ENNReal.ofReal_ne_top hm M hmeas hMTP)

end MakWindow
