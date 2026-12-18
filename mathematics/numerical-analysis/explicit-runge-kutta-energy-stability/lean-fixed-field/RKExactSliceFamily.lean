
import RKOptionalExactSlice

namespace RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set MeasureTheory
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem exact_slices_at_all_stage_times
    {I : Type*} [Fintype I] (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (CT : ℝ≥0) (hC : LipschitzWith CT (sampleProjection u))
    (τ : I → ℝ) (p q : I → H) (i₀ : I) (ht₀ : τ i₀ = 0) (hp₀ : p i₀ = u) (hq₀ : q i₀ = 0)
    (L : ℝ≥0) (B r R ε Λ : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, τ i=τ j → i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, τ i=τ j → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ) + (Fintype.card I : ℝ)*(2*(L:ℝ)*ε)*((K:ℝ)/r) +
          (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε)) +
          (∑ i,-⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ) :
    ∃ g : Set.range τ → H → H,
      (∀ t, ContDiff ℝ ∞ (g t)) ∧ (∀ t x, ⟪x,g t x⟫_ℝ ≤ 0) ∧
      (∀ i, g ⟨τ i,Set.mem_range_self i⟩ (p i) = q i) ∧
      (∀ t : Set.range τ, (t : ℝ) = 0 → g t u = 0) ∧
      (∀ t x y, ‖g t x-g t y‖ ≤ Λ*‖x-y‖) := by
  classical
  let T := Set.range τ
  let cl (v : T) := {i : I // τ i=(v:ℝ)}
  let D (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have hdpos (i : I) : 0 ≤ D i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  have hfactor : 0 ≤ 1+R*(K:ℝ)/r := by positivity
  have each (v : T) : ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i : cl v, g (p i)=q i) ∧
      ((v : ℝ) = 0 → g u=0) ∧ ∀ x y, ‖g x-g y‖ ≤ Λ*‖x-y‖ := by
    let o : Option (cl v) := if hv : (v:ℝ)=0 then some ⟨i₀,ht₀.trans hv.symm⟩ else none
    have hao (i : cl v) (hi : o=some i) : p i=u ∧ q i=0 := by
      unfold o at hi
      split_ifs at hi with hh
      · have he : (⟨i₀,ht₀.trans hh.symm⟩ : cl v)=i := Option.some.inj hi
        rw [← he]
        exact ⟨hp₀,hq₀⟩
    obtain ⟨g,hgc,hgo,hga,hg0,hgl⟩ := smooth_exact_semibounded_slice_with_optional_anchor μ u hu CT hC
      (fun i : cl v => p i) (fun i : cl v => q i) L B r R ε hB hr hR hε
      (fun i => hnear i) (fun i => hball i)
      (fun i j hij => hsep i j (i.property.trans j.property.symm) (fun he => hij (Subtype.ext he)))
      o hao (fun i => hqnorm i) (fun i => hsem i)
      (fun i j => hpair i j (i.property.trans j.property.symm)) ψ hOut K hψ
    refine ⟨g,hgc,hgo,hga,?_,fun x y => (hgl x y).trans ?_⟩
    · intro hh
      exact hg0 ⟨i₀,ht₀.trans hh.symm⟩ (by simp [o,hh])
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine le_trans ?_ hΛ
      have hcard : (Fintype.card (cl v) : ℝ) ≤ (Fintype.card I : ℝ) := by
        exact_mod_cast Fintype.card_le_of_injective (fun j : cl v => (j : I)) Subtype.val_injective
      have hD : (∑ i : {i : I // τ i=(v:ℝ)}, D i) ≤ ∑ i : I,D i := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun i => τ i=(v:ℝ)) D]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hdpos i)
      refine add_le_add (add_le_add (add_le_add_left ?_ _) ?_) (mul_le_mul_of_nonneg_right hD hfactor)
      · apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (K:ℝ)/r)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      · apply mul_le_mul_of_nonneg_left _ CT.2
        exact add_le_add_left (mul_le_mul_of_nonneg_right hcard (by positivity)) _
  choose g hgc hgo hdat hzero hgl using each
  exact ⟨g,hgc,hgo,fun i => hdat ⟨τ i,Set.mem_range_self i⟩ ⟨i,rfl⟩,hzero,hgl⟩

end
end RKExactExtension
