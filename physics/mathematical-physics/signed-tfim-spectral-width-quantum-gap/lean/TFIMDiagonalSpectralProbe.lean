import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace SignedTFIM
open scoped BigOperators RealInnerProductSpace

/-- Ground-state multiplication by a real diagonal observable. -/
def diagonalAct {σ : Type*} (f : σ → ℝ) (ψ : EuclideanSpace ℝ σ) :
    EuclideanSpace ℝ σ := WithLp.toLp 2 (fun x => f x * ψ x)

theorem diagonalAct_surjective {σ : Type*} (ψ : EuclideanSpace ℝ σ)
    (hψ : ∀ x, ψ x ≠ 0) : Function.Surjective (fun f => diagonalAct f ψ) := by
  intro u
  refine ⟨fun x => u x / ψ x, ?_⟩
  ext x
  change u x / ψ x * ψ x = u x
  exact div_mul_cancel₀ _ (hψ x)

/-- Ground-state connected imaginary-time covariance in the full real spectral resolution. -/
noncomputable def diagonalSpectralCov {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) (i₀ : ι)
    (E : ι → ℝ) (f : σ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i₀,
    Real.exp (-((E j)-(E i₀))*t) * (inner ℝ (e j) (diagonalAct f (e i₀)))^2

/-- The actual all-diagonal-observable spectral argument: each excited eigenspace is
    sampled by a suitable real diagonal multiplication, not only linear spins. -/
theorem full_gap_of_diagonal_decay {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) (i₀ : ι) (E : ι → ℝ)
    (hp : ∀ x, e i₀ x ≠ 0) (γ : ℝ)
    (decay : ∀ (f : σ → ℝ), ∃ C : ℝ, ∀ t ≥ 0,
      diagonalSpectralCov e i₀ E f t ≤ C * Real.exp (-γ*t)) :
    ∀ j ≠ i₀, γ ≤ E j-E i₀ := by
  intro j hj
  obtain ⟨f,hf⟩ := diagonalAct_surjective (e i₀) hp (e j)
  obtain ⟨C,hC⟩ := decay f
  have low (t : ℝ) :
      Real.exp (-((E j)-(E i₀))*t) ≤ diagonalSpectralCov e i₀ E f t := by
    have H : Real.exp (-((E j)-(E i₀))*t) *
        (inner ℝ (e j) (diagonalAct f (e i₀)))^2 ≤ diagonalSpectralCov e i₀ E f t := by
      unfold diagonalSpectralCov
      exact Finset.single_le_sum (f := fun k => Real.exp (-(E k-E i₀)*t) *
        (inner ℝ (e k) (diagonalAct f (e i₀)))^2)
        (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hf' : diagonalAct f (e i₀) = e j := hf
    rw [hf', real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one j, one_pow, one_pow, mul_one] at H
    exact H
  by_contra hn
  let d := γ-(E j-E i₀)
  have hd : 0 < d := by dsimp [d]; linarith
  let t := (|C|+1)/d
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h := (low t).trans (hC t ht)
  have hE : Real.exp (d*t) ≤ C := by
    rw [show d*t = -((E j)-(E i₀))*t - (-γ*t) by dsimp [d]; ring, Real.exp_sub]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h
  have hdt : d*t = |C|+1 := by dsimp [t]; field_simp
  rw [hdt] at hE
  linarith [Real.add_one_le_exp (|C|+1), le_abs_self C]

#print axioms diagonalAct_surjective
#print axioms full_gap_of_diagonal_decay
end SignedTFIM
