import RKBoundedTimeGluing
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
noncomputable section
theorem smooth_semibounded_time_samples_bounded
    {I : Type*} [Fintype I] (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (C : ℝ≥0) (hC : LipschitzWith C (sampleProjection u))
    (τ : I → ℝ) (p q : I → H) (L : ℝ≥0) (B r R ε Λ : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, τ i=τ j → i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, τ i=τ j → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ) :
    ∃ f : ℝ × H → H, (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧ (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧
      (∀ i, ‖f (τ i,p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ Λ*‖x-y‖ := by
  classical
  let T := Set.range τ
  letI : Fintype T := (Set.finite_range τ).fintype
  let cl (v : T) := {i : I // τ i=(v:ℝ)}
  let D (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have Dpos (i : I) : 0 ≤ D i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  have hfactor : 0 ≤ 1+R*(K:ℝ)/r := by positivity
  have hΛ0 : 0 ≤ Λ := (add_nonneg (add_nonneg L.2 (mul_nonneg C.2 hB))
    (mul_nonneg (Finset.sum_nonneg (fun i _ => Dpos i)) hfactor)).trans hΛ
  have each (v : T) : ∃ g : H → H, (∃ M : ℝ, ∀ x, ‖g x‖≤M) ∧ ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i : cl v, ‖g (p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ x y, ‖g x-g y‖ ≤ Λ*‖x-y‖ := by
    obtain ⟨g,hgb,hgc,hgo,hga,hgl⟩ := smooth_semibounded_slice_bounded μ u hu C hC
      (fun i : cl v => p i) (fun i : cl v => q i) L B r R ε hB hr hR hε
      (fun i => hnear i) (fun i => hball i)
      (fun i j hij => hsep i j (i.property.trans j.property.symm) (fun he => hij (Subtype.ext he)))
      (fun i => hqnorm i) (fun i => hsem i)
      (fun i j => hpair i j (i.property.trans j.property.symm)) ψ hOut K hψ
    refine ⟨g,hgb,hgc,hgo,hga,fun x y => (hgl x y).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ hΛ
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ hfactor
    change (∑ i : {i : I // τ i=(v:ℝ)}, D i) ≤ ∑ i : I,D i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => τ i=(v:ℝ)) D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Dpos i)
  choose v hbound hv hlo hdata hvL using each
  obtain ⟨g,hgb,hg,hgmatch,hgo,hgl⟩ := smooth_time_gluing_bounded (fun t : T => t.val) Subtype.val_injective v hv Λ hΛ0 hvL hlo hbound
  refine ⟨g,hgb,hg,hgo,fun i => ?_,hgl⟩
  let t : T := ⟨τ i,Set.mem_range_self i⟩
  rw [hgmatch t]
  exact hdata t ⟨i,rfl⟩
end
end RKExactExtension
#print axioms RKExactExtension.smooth_semibounded_time_samples_bounded
