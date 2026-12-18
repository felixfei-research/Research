import CDBipHankel
import Mathlib.Data.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

def outer {I : Type*} (v : I→ℂ) : I→I→ℂ := fun i j => v i * star (v j)

/-- The two-coordinate test used to force each positive summand into an exact
weighted anti-diagonal subspace. -/
def contrast {I : Type*} (b : I→I→ℂ) (i j : I) (u v : ℂ) :=
  (u*star u*b i i - u*star v*b i j -
     v*star u*b j i +v*star v*b j j).re

theorem contrast_outer {I : Type*} (w : I→ℂ) (i j : I) (u v : ℂ) :
    contrast (outer w) i j u v=Complex.normSq (u*w i-v*w j) := by
  unfold contrast outer
  have H : u*star u*(w i*star (w i))-u*star v*(w i*star (w j))-
        v*star u*(w j*star (w i))+v*star v*(w j*star (w j)) =
        (u*w i-v*w j)*star (u*w i-v*w j) := by
    simp only [star_sub,star_mul]
    ring
  rw [H]
  exact congrArg Complex.re (Complex.mul_conj _)

theorem positive_terms_in_contrast_kernel {I W : Type*} (S : Finset W)
    (p : W→ℝ) (w : W→I→ℂ) (i j : I) (u v : ℂ)
    (hp : ∀ k∈S, 0<p k)
    (h : contrast (fun i j=>∑ k∈S, (p k:ℂ)*outer (w k) i j) i j u v=0) :
    ∀ k∈S, u*w k i=v*w k j := by
  have hsum : ∑ k∈S, p k * Complex.normSq (u*w k i-v*w k j)=0 := by
    calc
      _ = ∑ k∈S, p k * contrast (outer (w k)) i j u v := by simp [contrast_outer]
      _ = contrast (fun i j=>∑ k∈S, (p k:ℂ)*outer (w k) i j) i j u v := by
        unfold contrast
        simp_rw [show ∀ (r : ℝ) (z : ℂ), r*z.re=((r:ℂ)*z).re by
          intro r z; simp [Complex.mul_re]]
        rw [←Complex.re_sum]
        · simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
          apply congrArg Complex.re
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = 0 := h
  intro k hk
  have hK : p k*Complex.normSq (u*w k i-v*w k j)=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k hk=>mul_nonneg (hp k hk).le (Complex.normSq_nonneg _))).mp hsum k hk
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hK).resolve_left (hp k hk).ne'))

#print axioms positive_terms_in_contrast_kernel
end CDBipartite
