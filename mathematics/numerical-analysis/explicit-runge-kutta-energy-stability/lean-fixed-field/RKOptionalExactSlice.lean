import RKSharpInterpolation

namespace RKExactExtension
open scoped BigOperators ContDiff NNReal
open Set Metric
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem smooth_exact_sample_correction
    {I : Type*} [Fintype I] [DecidableEq I]
    (p e : I → H) (r E : ℝ) (hr : 0 < r) (he : ∀ i, ‖e i‖ ≤ E)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ C : H → H, ContDiff ℝ ∞ C ∧
      (∀ i, C (p i) = e i) ∧
      (∀ x, ‖C x‖ ≤ (Fintype.card I : ℝ)*E) ∧
      (∀ x y, ‖C x-C y‖ ≤ (Fintype.card I : ℝ)*E*((K:ℝ)/r)*‖x-y‖) := by
  let χ (i : I) := bumpAtScale ψ r (p i)
  let C (x : H) : H := ∑ i, χ i x • e i
  refine ⟨C,?_,?_,?_,?_⟩
  · apply ContDiff.sum
    intro i _
    exact (ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))).smul contDiff_const
  · intro i
    dsimp [C]
    rw [Finset.sum_eq_single i]
    · have hi : χ i (p i) = 1 := by
        dsimp [χ,bumpAtScale]
        rw [sub_self,smul_zero]
        exact ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [hi]
    · intro j _ hji
      have h : χ j (p i) = 0 := by
        apply ψ.zero_of_le_dist
        rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          ← div_eq_inv_mul,le_div_iff₀ hr,one_mul,← dist_eq_norm]
        exact hsep i j hji.symm
      simp [h]
    · simp
  · intro x
    calc
      ‖C x‖ ≤ ∑ i, ‖χ i x • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, E := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : 0 ≤ χ i x := ψ.nonneg
        have h1 : χ i x ≤ 1 := ψ.le_one
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using he i)
      _ = _ := by simp
  · intro x y
    have hdiff : C x-C y = ∑ i, (χ i x-χ i y) • e i := by
      simp [C,sub_smul,Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      _ ≤ ∑ i, ‖(χ i x-χ i y) • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, E*((K:ℝ)/r)*‖x-y‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        have he' : |χ i x-χ i y| ≤ (K:ℝ)/r*‖x-y‖ := by
          have ht := hψ.dist_le_mul (r⁻¹ • (x-p i)) (r⁻¹ • (y-p i))
          rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
            Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at ht
          change |χ i x-χ i y| ≤ _ at ht
          calc
            _ ≤ (K:ℝ)*(r⁻¹*‖x-y‖) := ht
            _ = _ := by ring
        calc
          _ ≤ ((K:ℝ)/r*‖x-y‖)*E :=
            mul_le_mul he' (he i) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := by simp; ring

end
end RKExactExtension

namespace RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
theorem smooth_exact_semibounded_slice_with_optional_anchor
    {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (CT : ℝ≥0) (hC : LipschitzWith CT (sampleProjection u))
    (p q : I → H) (L : ℝ≥0) (B r R ε : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (anchor : Option I) (ha0 : ∀ i, anchor = some i → p i = u ∧ q i = 0)
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i, g (p i)=q i) ∧ (∀ i, anchor = some i → g u = 0) ∧
      ∀ x y, ‖g x-g y‖ ≤
        ((L:ℝ) + (Fintype.card I : ℝ)*(2*(L:ℝ)*ε)*((K:ℝ)/r) +
          (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε)) + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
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
  obtain ⟨b,hbs,hbo,hbe,hbl⟩ :=
    scaled_radial_data p d hdn ψ hOut K hψ r R hr hR hball hsep

  let shift := anchor.elim (0 : H) (fun _ => a u)
  let e (i : I) := q i - (a (p i)-shift)
  let E := 2*(L:ℝ)*ε
  have hsh : ‖shift‖ ≤ (L:ℝ)*ε := by
    cases ho : anchor with
    | none => simp [shift,ho]; positivity
    | some j =>
      obtain ⟨hp,hq⟩ := ha0 j ho
      have h := hae (p j)
      rw [hwi j,hq,hp,dist_zero_right] at h
      simpa [shift,ho] using h
  have hshB : ‖shift‖ ≤ B := by
    cases ho : anchor with
    | none => simpa [shift,ho] using hB
    | some j => simpa [shift,ho] using han u
  have he (i : I) : ‖e i‖ ≤ E := by
    have h := hae (p i)
    rw [hwi i,dist_eq_norm] at h
    have hh : e i = -(a (p i)-q i)+shift := by dsimp [e]; abel
    rw [hh]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; dsimp [E]; linarith [hsh])
  obtain ⟨W,hWs,hWe,hWn,hWl⟩ := smooth_exact_sample_correction p e r E hr he hsep ψ hOut K hψ
  let v (x : H) := a x-shift+W x
  have hvs : ContDiff ℝ ∞ v := (has.sub contDiff_const).add hWs
  have hvn (x : H) : ‖v x‖ ≤ 2*B+(Fintype.card I : ℝ)*E :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith [han x,hshB])) (hWn x))
  have hvl (x y : H) : ‖v x-v y‖ ≤ ((L:ℝ)+(Fintype.card I : ℝ)*E*((K:ℝ)/r))*‖x-y‖ := by
    have hh : v x-v y = (a x-a y)+(W x-W y) := by dsimp [v]; abel
    rw [hh,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (by simpa [dist_eq_norm] using hal.dist_le_mul x y) (hWl x y))
  let g (x : H) := T x (v x) + b x
  have hg (i : I) : g (p i)=q i := by
    have hvi : v (p i)=q i := by dsimp [v]; rw [hWe]; dsimp [e]; abel
    dsimp [g]
    rw [hvi,hTsample _ (hnear i),hbe i]
    simp only [d,neg_div,neg_smul]
    abel
  refine ⟨g,(hTc.clm_apply hvs).add hbs,?_,hg,?_,?_⟩
  · intro x
    simp only [g,inner_add_right,T,hTorth,zero_add]
    exact hbo x
  · intro j hj
    obtain ⟨hp,hq⟩ := ha0 j hj
    simpa [hp,hq] using hg j
  · intro x y
    have hh : g x-g y = T x (v x-v y) + (T x-T y) (v y) + (b x-b y) := by
      dsimp [g]
      simp only [map_sub,ContinuousLinearMap.sub_apply]
      abel
    have e₁ : ‖T x (v x-v y)‖ ≤ ((L:ℝ)+(Fintype.card I : ℝ)*E*((K:ℝ)/r))*‖x-y‖ := by
      refine ((T x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg _)).trans ?_)
      simpa using hvl x y
    have e₂ : ‖(T x-T y) (v y)‖ ≤ (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*E)*‖x-y‖ := by
      have ht : ‖T x-T y‖ ≤ (CT:ℝ)*‖x-y‖ := by simpa [T,dist_eq_norm] using hC.dist_le_mul x y
      exact ((T x-T y)).le_opNorm _ |>.trans
        ((mul_le_mul ht (hvn y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    rw [hh]
    calc
      _ ≤ ‖T x (v x-v y)‖ + ‖(T x-T y) (v y)‖ + ‖b x-b y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := (add_le_add (add_le_add e₁ e₂) (hbl x y)).trans_eq (by dsimp only [E,d]; ring)

#print axioms smooth_exact_semibounded_slice_with_optional_anchor
end
end RKExactExtension

namespace RKExactExtension
open scoped ContDiff InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem multiply_cutoff_at_anchor
    (g : H → H) (φ : H → ℝ) (u : H) (L K r : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hr : 0 < r)
    (hgu : g u = 0) (hv : ∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφL : ∀ x y, |φ x-φ y| ≤ (K/r)*‖x-y‖)
    (hφout : ∀ x y, r ≤ ‖x-u‖ → r ≤ ‖y-u‖ → φ x = φ y) :
    ∀ x y, ‖φ x • g x-φ y • g y‖ ≤ (L+K*L)*‖x-y‖ := by
  have hbound (x : H) : ‖g x‖ ≤ L*‖x-u‖ := by simpa [hgu] using hv x u
  have hone (x y : H) (hy : ‖y-u‖ ≤ r) :
      ‖φ x • g x-φ y • g y‖ ≤ (L+K*L)*‖x-y‖ := by
    have h : φ x • g x-φ y • g y =
        φ x • (g x-g y)+(φ x-φ y) • g y := by simp [smul_sub,sub_smul] <;> abel
    rw [h]
    calc
      _ ≤ ‖φ x • (g x-g y)‖+‖(φ x-φ y) • g y‖ := norm_add_le _ _
      _ ≤ L*‖x-y‖+((K/r)*‖x-y‖)*(L*r) := by
        apply add_le_add
        · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ x).1]
          exact (mul_le_mul_of_nonneg_right (hφ x).2 (norm_nonneg _)).trans (by simpa using hv x y)
        · rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul (hφL x y)
            ((hbound y).trans (mul_le_mul_of_nonneg_left hy hL)) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [ne_of_gt hr] <;> ring
  intro x y
  by_cases hy : ‖y-u‖ ≤ r
  · exact hone x y hy
  · by_cases hx : ‖x-u‖ ≤ r
    · simpa [norm_sub_rev] using hone y x hx
    · have heq := hφout x y (le_of_lt (lt_of_not_ge hx)) (le_of_lt (lt_of_not_ge hy))
      rw [heq,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ y).1]
      calc
        _ ≤ L*‖x-y‖ := (mul_le_mul_of_nonneg_right (hφ y).2 (norm_nonneg _)).trans (by simpa using hv x y)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

end
end RKExactExtension

#print axioms RKExactExtension.multiply_cutoff_at_anchor
