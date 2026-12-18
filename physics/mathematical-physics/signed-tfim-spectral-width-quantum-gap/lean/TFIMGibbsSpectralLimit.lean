import TFIMDiagonalSpectralProbe

namespace SignedTFIM
open scoped BigOperators Topology
open Filter

noncomputable def shiftedGibbsWeight (E₀ E β : ℝ) := Real.exp (-(E-E₀)*β)

theorem shiftedGibbsWeight_limit {E₀ E : ℝ} (h : E₀<E) :
    Tendsto (shiftedGibbsWeight E₀ E) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

noncomputable def spectralGibbsMean {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (i₀ : ι) (a : ι → ℝ) (β : ℝ) :=
  (∑ i, shiftedGibbsWeight (E i₀) (E i) β * a i) /
    ∑ i, shiftedGibbsWeight (E i₀) (E i) β

theorem spectralGibbsMean_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (i₀ : ι) (hg : ∀ j ≠ i₀, E i₀ < E j) (a : ι → ℝ) :
    Tendsto (spectralGibbsMean E i₀ a) atTop (𝓝 (a i₀)) := by
  have H (f : ι → ℝ) : Tendsto
      (fun β : ℝ => ∑ i, shiftedGibbsWeight (E i₀) (E i) β * f i) atTop (𝓝 (f i₀)) := by
    have H₁ (i : ι) : Tendsto (fun β : ℝ => shiftedGibbsWeight (E i₀) (E i) β * f i)
        atTop (𝓝 (if i=i₀ then f i else 0)) := by
      by_cases hi : i=i₀
      · subst i; simp [shiftedGibbsWeight,tendsto_const_nhds]
      · simpa [hi] using (shiftedGibbsWeight_limit (hg i hi)).mul_const (f i)
    simpa using (tendsto_finset_sum Finset.univ (fun i _ => H₁ i))
  have q := (H a).div (H (fun _ => 1)) one_ne_zero
  simpa [spectralGibbsMean] using q

noncomputable def gibbsSpectralDiagonalCov {σ ι : Type*} [Fintype σ] [Fintype ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) (i₀ : ι)
    (E : ι → ℝ) (f : σ → ℝ) (t β : ℝ) : ℝ :=
  spectralGibbsMean E i₀
    (fun i => ∑ j, Real.exp (-(E j-E i)*t) *
      (inner ℝ (e j) (diagonalAct f (e i)))^2) β -
    (spectralGibbsMean E i₀ (fun i => inner ℝ (e i) (diagonalAct f (e i))) β)^2

theorem gibbsSpectralDiagonalCov_limit {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) (i₀ : ι)
    (E : ι → ℝ) (hg : ∀ j ≠ i₀, E i₀ < E j) (f : σ → ℝ) (t : ℝ) :
    Tendsto (gibbsSpectralDiagonalCov e i₀ E f t) atTop (𝓝 (diagonalSpectralCov e i₀ E f t)) := by
  unfold gibbsSpectralDiagonalCov
  convert (spectralGibbsMean_limit E i₀ hg _).sub
    ((spectralGibbsMean_limit E i₀ hg _).pow 2) using 2
  unfold diagonalSpectralCov
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  simp

#print axioms gibbsSpectralDiagonalCov_limit
end SignedTFIM
