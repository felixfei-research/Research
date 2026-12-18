import ZwartShiftBound
open MeasureTheory Set Filter
open scoped ENNReal
namespace ZwartRough

theorem diff_fourth_bound (x y : ℝ) : (x-y)^4≤8*(x^4+y^4) := by
  have h₁ : |x-y|^2 ≤ (|x|+|y|)^2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _
  have h₂ : (|x|+|y|)^2 ≤ 2*(x^2+y^2) := by
    have h := sq_nonneg (|x|-|y|)
    nlinarith only [h,sq_abs x,sq_abs y]
  have h₃ : (|x-y|^2)^2≤(2*(x^2+y^2))^2 :=
    pow_le_pow_left₀ (sq_nonneg _) (h₁.trans h₂) _
  rw [sq_abs] at h₃
  nlinarith only [h₃,sq_nonneg (x^2-y^2)]

theorem independent_difference {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi₁ : Integrable (fun x : ℝ=>x) μ)
    (hi₂ : Integrable (fun x : ℝ=>x^2) μ)
    (hi₄ : Integrable (fun x : ℝ=>x^4) μ) :
    Integrable (fun x : ℝ×ℝ => (x.1-x.2)^2) (μ.prod μ) ∧
    Integrable (fun x : ℝ×ℝ => (x.1-x.2)^4) (μ.prod μ) ∧
    (∫ x : ℝ×ℝ,(x.1-x.2)^2 ∂μ.prod μ) =
      2*((∫ x,x^2 ∂μ)-(∫ x,x ∂μ)^2) ∧
    (∫ x : ℝ×ℝ,(x.1-x.2)^4 ∂μ.prod μ)≤16*(∫ x,x^4 ∂μ) := by
  have lifts (f : ℝ→ℝ) (hf : Integrable f μ) :
      Integrable (fun x : ℝ×ℝ=>f x.1) (μ.prod μ) ∧
      Integrable (fun x : ℝ×ℝ=>f x.2) (μ.prod μ) :=
    ⟨((memLp_one_iff_integrable.mpr hf).comp_fst μ).integrable le_rfl,
     ((memLp_one_iff_integrable.mpr hf).comp_snd μ).integrable le_rfl⟩
  obtain ⟨hF₂,hS₂⟩ := lifts _ hi₂
  obtain ⟨hF₄,hS₄⟩ := lifts _ hi₄
  have hcross : Integrable (fun z : ℝ×ℝ=>z.1*z.2) (μ.prod μ) := by
    exact Integrable.mul_prod hi₁ hi₁
  have first (k : ℕ) : (∫ z : ℝ×ℝ,z.1^k ∂μ.prod μ) = ∫ x,x^k ∂μ := by
    simpa only [measureReal_univ_eq_one,one_smul] using
      (integral_fun_fst (μ:=μ) (ν:=μ) (fun x : ℝ=>x^k))
  have second (k : ℕ) : (∫ z : ℝ×ℝ,z.2^k ∂μ.prod μ) = ∫ x,x^k ∂μ := by
    simpa only [measureReal_univ_eq_one,one_smul] using
      (integral_fun_snd (μ:=μ) (ν:=μ) (fun x : ℝ=>x^k))
  have cross : (∫ z : ℝ×ℝ,z.1*z.2 ∂μ.prod μ) = (∫ x,x ∂μ)^2 := by
    simpa only [pow_two] using
      (integral_prod_mul (μ:=μ) (ν:=μ) (fun x : ℝ=>x) (fun x : ℝ=>x))
  let F₂ := fun z : ℝ×ℝ=>z.1^2
  let S₂ := fun z : ℝ×ℝ=>z.2^2
  let C := fun z : ℝ×ℝ=>z.1*z.2
  have he : (fun z : ℝ×ℝ=>(z.1-z.2)^2) = fun z=> (F₂ z + S₂ z) - 2*C z := by
    funext z; dsimp [F₂,S₂,C]; ring
  have hzi : Integrable (fun z : ℝ×ℝ => (z.1-z.2)^2) (μ.prod μ) := by
    rw [he]
    exact (hF₂.add hS₂).sub (hcross.const_mul 2)
  let Q := fun z : ℝ×ℝ=>8*(z.1^4+z.2^4)
  have hQi : Integrable Q (μ.prod μ) := (hF₄.add hS₄).const_mul 8
  have hq : Integrable (fun z : ℝ×ℝ=>(z.1-z.2)^4) (μ.prod μ) :=
    hQi.mono' (by fun_prop) (Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact diff_fourth_bound z.1 z.2))
  refine ⟨hzi,hq,?_,?_⟩
  · rw [he]
    have hs : (∫ z,(F₂ z+S₂ z)-2*C z ∂μ.prod μ) =
        (∫ z,F₂ z+S₂ z ∂μ.prod μ)-(∫ z,2*C z ∂μ.prod μ) :=
      integral_sub (hF₂.add hS₂) (hcross.const_mul 2)
    have ha : (∫ z,F₂ z+S₂ z ∂μ.prod μ) =
        (∫ z,F₂ z ∂μ.prod μ)+(∫ z,S₂ z ∂μ.prod μ) := integral_add hF₂ hS₂
    rw [hs,ha]
    simp only [F₂,S₂,C,integral_const_mul,first,second,cross]
    ring
  · have hp := integral_mono hq hQi (fun z=>diff_fourth_bound z.1 z.2)
    have hd : (∫ z,Q z ∂μ.prod μ) =
        8*((∫ z : ℝ×ℝ,z.1^4 ∂μ.prod μ)+(∫ z : ℝ×ℝ,z.2^4 ∂μ.prod μ)) := by
      unfold Q
      rw [integral_const_mul]
      exact congrArg (8*·) (integral_add hF₄ hS₄)
    rw [hd,first,second] at hp
    linarith

end ZwartRough
