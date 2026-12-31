import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

open Filter Set
open scoped Topology
namespace RKFullPaper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_solution_on (f : ℝ × E → E) (y : ℝ → E) (s : Set ℝ)
    (hs : IsOpen s) (hf : ContDiff ℝ ⊤ f)
    (hODE : ∀ x ∈ s, HasDerivAt y (f (x,y x)) x) (m : ℕ) :
    ContDiffOn ℝ m y s := by
  have hd : DifferentiableOn ℝ y s := fun x hx => (hODE x hx).differentiableAt.differentiableWithinAt
  induction m with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hd, by simp, ?_⟩
    have h := (hf.of_le (show (n : WithTop ℕ∞) ≤ ⊤ from le_top)).comp_contDiffOn (contDiff_id.contDiffOn.prodMk ih)
    apply h.congr
    intro x hx
    exact (hODE x hx).deriv

theorem smooth_solution_at (f : ℝ × E → E) (y : ℝ → E) (t : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hODE : ∀ᶠ s in 𝓝 t, HasDerivAt y (f (s,y s)) s)
    (m : ℕ) : ContDiffAt ℝ m y t := by
  obtain ⟨s, hs, ho, ht⟩ := mem_nhds_iff.mp hODE
  exact (smooth_solution_on f y s ho hf (fun x hx => hs hx) m t ht).contDiffAt (ho.mem_nhds ht)

end RKFullPaper
#print axioms RKFullPaper.smooth_solution_at
