import RKBoundedRadialSamples
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
noncomputable section
theorem smooth_semibounded_slice_bounded
    {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (C : ℝ≥0) (hC : LipschitzWith C (sampleProjection u))
    (p q : I → H) (L : ℝ≥0) (B r R ε : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ g : H → H, (∃ M : ℝ, ∀ x, ‖g x‖≤M) ∧ ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i, ‖g (p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ x y, ‖g x-g y‖ ≤
        ((L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  classical
  let T := sampleProjection u
  obtain ⟨hTc,_,hTnorm,hTorth,hTsample⟩ := sampleProjection_structure u hu
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hn
    have hh := hsep i j hn
    rw [hij, dist_self] at hh
    linarith
  let s := Set.range p
  let f (x : H) := if h : x ∈ s then q (Classical.choose h) else 0
  have hfi (i : I) : f (p i) = q i := by
    have hm : p i ∈ s := mem_range_self _
    change (if h : p i ∈ s then q (Classical.choose h) else 0) = q i
    rw [dif_pos hm]
    congr 1
    exact hp (Classical.choose_spec hm)
  have fL : LipschitzOnWith L f s :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      simpa only [hfi] using hpair i j)
  obtain ⟨v,hv,hve⟩ := kirszbraun_on_hilbert_proper s f L fL
  obtain ⟨cl,hcl, hclnorm, hcle⟩ := exists_bounded_nonexpansive_retraction (E:=H) B hB
  let w := cl ∘ v
  have hw : LipschitzWith L w := by simpa [w,one_mul] using hcl.comp hv
  have hwi (i : I) : w (p i) = q i := by
    have hvi := hve (mem_range_self i)
    rw [hfi] at hvi
    simp [w,hvi,hcle _ (hqnorm i)]
  obtain ⟨a,has,hal,hae,han⟩ := smooth_lipschitz_approx μ w L hw ε hε B (fun x => hclnorm _)
  let d (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have hdn (i : I) : 0 ≤ d i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  obtain ⟨b,⟨Mb,hMb⟩,hbs,hbo,hbe,hbl⟩ :=
    scaled_radial_data_bounded p d hdn ψ hOut K hψ r R hr hR hball hsep
  let g (x : H) := T x (a x) + b x
  refine ⟨g,?_,hTc.clm_apply has |>.add hbs,?_,?_,?_⟩
  · refine ⟨B+Mb,fun x=>?_⟩
    exact (norm_add_le _ _).trans (add_le_add (((T x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg _)).trans (by simpa using han x))) (hMb x))
  · intro x
    simp only [g,inner_add_right,T,hTorth,zero_add]
    exact hbo x
  · intro i
    have heq : T (p i) (q i) + b (p i) = q i := by
      rw [hTsample _ (hnear i),hbe i]
      simp only [d,neg_div,neg_smul]
      abel
    have hde : g (p i)-q i = T (p i) (a (p i)-q i) := by
      rw [map_sub]
      calc
        _ = T (p i) (a (p i)) + b (p i) - (T (p i) (q i) + b (p i)) := by rw [heq]
        _ = _ := by abel
    have he := hae (p i)
    rw [hwi i,dist_eq_norm] at he
    rw [hde]
    exact ((T (p i)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hTnorm _) (norm_nonneg _)).trans (by simpa using he))
  · intro x y
    have hh : g x-g y = T x (a x-a y) + (T x-T y) (a y) + (b x-b y) := by
      dsimp [g]
      simp only [map_sub,ContinuousLinearMap.sub_apply]
      abel
    have e₁ : ‖T x (a x-a y)‖ ≤ (L:ℝ)*‖x-y‖ := by
      refine ((T x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg _)).trans ?_)
      simpa [dist_eq_norm] using hal.dist_le_mul x y
    have e₂ : ‖(T x-T y) (a y)‖ ≤ (C:ℝ)*B*‖x-y‖ := by
      have ht : ‖T x-T y‖ ≤ (C:ℝ)*‖x-y‖ := by simpa [T,dist_eq_norm] using hC.dist_le_mul x y
      exact ((T x-T y).le_opNorm _).trans
        ((mul_le_mul ht (han y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    rw [hh]
    calc
      _ ≤ ‖T x (a x-a y)‖ + ‖(T x-T y) (a y)‖ + ‖b x-b y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := by nlinarith [hbl x y]
end
end RKExactExtension
#print axioms RKExactExtension.smooth_semibounded_slice_bounded
