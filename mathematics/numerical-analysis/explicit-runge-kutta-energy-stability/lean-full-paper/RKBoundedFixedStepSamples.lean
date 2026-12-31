import RKBoundedTimeSamples
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKUniform
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
noncomputable section
theorem smooth_fixed_step_growth_from_finite_samples_bounded
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H) (hu : ‖u‖ = 1)
    (C : ℝ≥0) (hC : LipschitzWith C (RKExactExtension.sampleProjection u))
    (L : ℝ≥0) (B r R Λ : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 ≤ R)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, t+A.c i*h=t+A.c j*h → i≠j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, t+A.c i*h=t+A.c j*h → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hgrowth : ‖u‖ < ‖u+h • ∑ j,A.b j • q j‖) :
    ∃ f : ℝ × H → H, (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧ (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
       (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ Λ*‖x-y‖) ∧
       ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  obtain ⟨f,hf,hY,hstep⟩ := actual_witness_from_samples A t h u p q r hr hstage hsep
  have hΛ0 : 0 ≤ Λ := by
    refine le_trans ?_ hΛ
    apply add_nonneg (by positivity)
    apply mul_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun i _ => div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _))
  have hgf : ‖u‖ < ‖step A t h u f‖ := hstep.symm ▸ hgrowth
  obtain ⟨ε₀,hε₀,hrobust⟩ := strict_growth_robust A t h Λ u f hΛ0 hgf
  let ε := ε₀/(1+(L:ℝ))
  have hε : 0 < ε := div_pos hε₀ (by positivity)
  have hεle : (L:ℝ)*ε ≤ ε₀ := by
    have he : ε * (1+(L:ℝ)) = ε₀ := by dsimp [ε]; field_simp
    nlinarith
  obtain ⟨g,hgb,hgs,hgo,hdata,hgl⟩ :=
    RKExactExtension.smooth_semibounded_time_samples_bounded μ u hu C hC (fun i => t+A.c i*h)
      p q L B r R ε Λ hB hr hR hε hnear hball hsep hqnorm hsem hpair ψ hOut K hψ hΛ
  refine ⟨g,hgb,hgs,hgo,hgl,hrobust (fun s x => g (s,x)) hgl (fun i => ?_)⟩
  rw [hY i,hf i]
  exact (hdata i).trans hεle
end
end RKUniform
#print axioms RKUniform.smooth_fixed_step_growth_from_finite_samples_bounded
