import TFIMWittenAdmissibleTests
namespace SignedTFIM
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

noncomputable def gibbsUnweight (V : E → ℝ) (x : E) : ℝ := Real.exp (V x / 2)

lemma dirD_mul_of_diff (u x : E) (a b : E → ℝ)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    dirD u (a*b) x = dirD u a x*b x + a x*dirD u b x := by
  unfold dirD
  rw [(ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma gibbsUnweight_dirD (V : E → ℝ) (hV : Differentiable ℝ V) (u x : E) :
    dirD u (gibbsUnweight V) x = gibbsUnweight V x * (dirD u V x / 2) := by
  have hi : HasFDerivAt (fun y => V y/2) ((2:ℝ)⁻¹ • fderiv ℝ V x) x := by
    convert ((hV x).hasFDerivAt.const_smul ((2:ℝ)⁻¹)) using 1
    funext y
    simp [div_eq_mul_inv, mul_comm]
  have H := (Real.hasDerivAt_exp (V x / 2)).comp_hasFDerivAt x hi
  unfold dirD gibbsUnweight
  change (fderiv ℝ (Real.exp ∘ (fun y => V y/2)) x) u = _
  rw [H.fderiv]
  simp [div_eq_mul_inv, mul_left_comm, mul_comm]

lemma gibbsUnweight_contDiff {n : WithTop ℕ∞} (V : E → ℝ) (hV : ContDiff ℝ n V) :
    ContDiff ℝ n (gibbsUnweight V) :=
  (hV.div_const _).exp

/-- Exact unitary density change at the differential-expression level. The
spin log-partition only changes the resulting multiplication potential. -/
theorem gibbsGenerator_conjugation (b : I → E) (V g : E → ℝ)
    (hV : ContDiff ℝ 2 V) (hg : ContDiff ℝ 2 g) (x : E) :
    gibbsGenerator b V (gibbsUnweight V * g) x = gibbsUnweight V x *
      (∑ i, (-dirD (b i) (dirD (b i) g) x +
        ((dirD (b i) V x)^2/4-dirD (b i) (dirD (b i) V) x/2)*g x)) := by
  unfold gibbsGenerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let v := b i
  let W := gibbsUnweight V
  have hW : ContDiff ℝ 2 W := gibbsUnweight_contDiff V hV
  have hDv : ContDiff ℝ 1 (dirD v V) := dirD_contDiff v V hV (by norm_num)
  have hDg : ContDiff ℝ 1 (dirD v g) := dirD_contDiff v g hg (by norm_num)
  let a : E → ℝ := fun y => dirD v V y/2
  have ha : ContDiff ℝ 1 a := hDv.div_const 2
  have hP : dirD v (W*g) = (W*a)*g + W*(dirD v g) := by
    funext y
    rw [dirD_mul_of_diff v y W g (hW.differentiable (by norm_num) y)
      (hg.differentiable (by norm_num) y), gibbsUnweight_dirD V (hV.differentiable (by norm_num)) v y]
    rfl
  change dirD v V x * dirD v (W*g) x - dirD v (dirD v (W*g)) x =
    W x * (-dirD v (dirD v g) x + (dirD v V x^2/4-dirD v (dirD v V) x/2)*g x)
  rw [hP]
  have h₁ : DifferentiableAt ℝ (W*a) x := ((hW.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).mul ha).differentiable le_rfl x
  have h₂ := (hg.differentiable (by norm_num) x)
  have h₃ := hW.differentiable (by norm_num) x
  have h₄ := hDg.differentiable le_rfl x
  rw [show dirD v ((W*a)*g + W*dirD v g) x =
    dirD v ((W*a)*g) x + dirD v (W*dirD v g) x by
      unfold dirD
      exact congrArg (fun L : E →L[ℝ] ℝ => L v) (fderiv_add (h₁.mul h₂) (h₃.mul h₄)),
    dirD_mul_of_diff v x (W*a) g h₁ h₂,dirD_mul_of_diff v x W (dirD v g) h₃ h₄,
    dirD_mul_of_diff v x W a h₃ (ha.differentiable le_rfl x)]
  have haD : dirD v a x = dirD v (dirD v V) x/2 :=
    dirD_half_of_diff v x _ (hDv.differentiable le_rfl x)
  rw [haD]
  have hWD : dirD v W x = W x * (dirD v V x / 2) :=
    gibbsUnweight_dirD V (hV.differentiable (by norm_num)) v x
  rw [hWD]
  dsimp [a]
  ring

#print axioms gibbsGenerator_conjugation

open MeasureTheory
omit [NormedSpace ℝ E] in
theorem gibbsUnweight_integral_sq [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (V g : E → ℝ) (hV : Continuous V) :
    (∫ x, (gibbsUnweight V x * g x)^2 ∂gibbsMeasure μ V) = ∫ x, g x^2 ∂μ := by
  rw [gibbs_integral_eq _ _ _ hV]
  congr 1
  funext x
  rw [mul_pow]
  have H : gibbsUnweight V x ^ 2 * gibbsWeight V x = 1 := by
    unfold gibbsUnweight gibbsWeight
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, show V x/2+V x/2 + -V x = 0 by ring, Real.exp_zero]
  rw [mul_right_comm, H, one_mul]

#print axioms gibbsUnweight_integral_sq

theorem wittenVector_conjugation (b : I → E) (V : E → ℝ) (g : I → E → ℝ)
    (A : E → I → I → ℝ) (mass : ℝ) (hV : ContDiff ℝ 2 V)
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (i : I) (x : E) :
    gibbsGenerator b V (gibbsUnweight V * g i) x +
      (∑ j, A x i j * (gibbsUnweight V x * g j x)) +
      mass * (gibbsUnweight V x * g i x) =
    gibbsUnweight V x * ((∑ j, (-dirD (b j) (dirD (b j) (g i)) x +
        ((dirD (b j) V x)^2/4-dirD (b j) (dirD (b j) V) x/2)*g i x)) +
      (∑ j, A x i j * g j x) + mass * g i x) := by
  rw [gibbsGenerator_conjugation b V (g i) hV (hg i) x]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  · ring

#print axioms wittenVector_conjugation
end SignedTFIM
