import QuantumPascal.Descent
import QuantumPascal.Concordance
import QuantumPascal.SignedProduct

namespace QuantumPascal

/-- Gutiérrez–Krattenthaler Conjecture 2, arXiv:2509.22648v1. -/
theorem original_conjecture : GKStatement qbinom Positive :=
  conjecture_of_product_and_positivity qbinom_product_rule qbinom_positive

/-- Conjecture 2 on its valid diagonal with the basis and order from Definition 3.1(3). -/
theorem paper_conjecture_two : PaperConjectureTwo := original_iff_paper.mp original_conjecture

/-- Explicit original parameter domain, arbitrary gap, and the four Laurent polynomials. -/
theorem strong_schur_log_concavity (n k α β i gap : ℤ)
    (hk : 0 ≤ k) (hn : k ≤ n) (hα : -1 ≤ α) (hβ : 0 ≤ β) (hi : 1 ≤ i) (hg : 0 ≤ gap) :
    let f := fun t => qbinom (n-α*t) (k+β*t)
    Positive (f (i+gap) * f i - f (i+gap+1) * f (i-1)) := by
  have h := original_conjecture n k α β i (i+gap) hk hn hα hβ hi (by omega)
  dsimp only [diagonal] at h
  dsimp only
  rwa [mul_comm (qbinom (n-α*(i+gap)) _), mul_comm (qbinom (n-α*(i+gap+1)) _)]

end QuantumPascal
