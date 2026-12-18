import LLLDetectorTail
namespace LLLCharge
noncomputable section


theorem absolutePeriodizedSum_bound (n : ℕ) {L x : ℝ}
    (hL : 1≤L) (hx : |x|≤L/2) :
    (∑' k : ℤ, |oscillator n (x+(k:ℝ)*L)|) ≤ sampleConst*((n:ℝ)+2)^2 := by
  let B : ℝ := (n:ℝ)+2
  have b1 : 1≤B := by dsimp [B]; have H := Nat.cast_nonneg (α := ℝ) n; linarith
  have bc : 0≤oscEnvelopeConstant n := Real.sqrt_nonneg _
  have c0 : 0<oscEnvelopeRate n := by unfold oscEnvelopeRate; positivity
  have c1 : oscEnvelopeRate n≤1 := by
    unfold oscEnvelopeRate
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have C : oscEnvelopeConstant n ≤ Real.sqrt Hconst * B := by
    unfold oscEnvelopeConstant Hconst
    rw [← Real.sqrt_sq (show 0≤B by linarith),← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by dsimp [B]; nlinarith [sq_nonneg ((n:ℝ)+1)]) (by positivity)
  obtain ⟨Hg,Hb⟩ := alias_explicit_grid_bound c0 hL hx
  have H : (∑' k : ℤ, |oscillator n (x+(k:ℝ)*L)|) ≤
      oscEnvelopeConstant n*imageGridBound (oscEnvelopeRate n) := by
    have K := (periodized_samples_absolutely_summable hL hx n).tsum_le_tsum
      (fun k : ℤ => oscillator_abs_gaussian_envelope n (x+(k:ℝ)*L)) (Hg.mul_left (oscEnvelopeConstant n))
    rw [tsum_mul_left] at K
    exact K.trans (mul_le_mul_of_nonneg_left Hb bc)
  have I : imageGridBound (oscEnvelopeRate n) ≤ (36*Real.exp 1)*B := by
    refine (imageGridBound_linear_inv c0).trans ?_
    have E : 4/oscEnvelopeRate n = 4*(4*(n:ℝ)+6) := by unfold oscEnvelopeRate; field_simp
    rw [E]
    have J : (2:ℝ)*(1+4*(4*(n:ℝ)+6)) ≤ 36*B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have A := mul_le_mul J (Real.exp_le_exp.mpr c1) (Real.exp_pos _).le
      (show 0≤36*B by positivity)
    convert A using 1 <;> ring
  refine H.trans ?_
  have G := mul_le_mul C I (by unfold imageGridBound; positivity)
    (show 0≤Real.sqrt Hconst*B by positivity)
  convert G using 1 <;> unfold sampleConst <;> dsimp [B] <;> ring

set_option maxHeartbeats 1000000 in
theorem absoluteDetectorFubini {r L x y : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hL : 1 ≤ L) (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) :
    Summable (fun z : ℕ × (ℤ × ℤ) =>
      r^z.1 * |oscillator z.1 (x+(z.2.1:ℝ)*L)| * |oscillator z.1 (y+(z.2.2:ℝ)*L)|) := by
  let X := fun n (j : ℤ) => |oscillator n (x+(j:ℝ)*L)|
  let Y := fun n (j : ℤ) => |oscillator n (y+(j:ℝ)*L)|
  let f := fun z : ℕ × (ℤ × ℤ) => r^z.1 * X z.1 z.2.1 * Y z.1 z.2.2
  change Summable f
  have fpos : 0 ≤ f := fun z => by dsimp [f,X,Y]; positivity
  have HY (n : ℕ) : Summable (Y n) := periodized_samples_absolutely_summable hL hy n
  have HX (n : ℕ) : Summable (X n) := periodized_samples_absolutely_summable hL hx n
  have H (n : ℕ) : Summable (fun jk => f (n,jk)) := by
    refine (summable_prod_of_nonneg (fun jk => fpos (n,jk))).mpr ⟨?_,?_⟩
    · intro j
      change Summable (fun k => (r^n * X n j)*Y n k)
      exact (HY n).mul_left (r^n * X n j)
    · change Summable (fun j => ∑' k, (r^n * X n j)*Y n k)
      simp_rw [tsum_mul_left]
      exact ((HX n).mul_left (r^n)).mul_right (∑' k, Y n k)
  refine (summable_prod_of_nonneg fpos).mpr ⟨H,?_⟩
  have E (n : ℕ) : (∑' jk, f (n,jk)) =
      r^n * (∑' j, X n j) * (∑' k, Y n k) := by
    rw [(H n).tsum_prod]
    change (∑' j, ∑' k, (r^n*X n j)*Y n k) = _
    simp only [tsum_mul_left, ← mul_assoc, tsum_mul_right]
  simp_rw [E]
  let ρ := (r+1)/2
  have hρ : r < ρ := by dsimp [ρ]; linarith
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨K,hK,hp⟩ := polynomial_geometric_majorant hr hρ
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (hr.trans hρ).le hρ').mul_left (sampleConst^2*K))
  have hB := mul_le_mul (absolutePeriodizedSum_bound n hL hx)
    (absolutePeriodizedSum_bound n hL hy)
    (tsum_nonneg (fun j => abs_nonneg _)) (by unfold sampleConst; positivity)
  calc
    r^n * (∑' j, X n j) * (∑' k, Y n k) ≤ r^n *
        ((sampleConst*((n:ℝ)+2)^2)*(sampleConst*((n:ℝ)+2)^2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB (pow_nonneg hr.le _)
    _ = sampleConst^2 * (r^n*((n:ℝ)+2)^4) := by ring
    _ ≤ (sampleConst^2*K)*ρ^n := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hp n) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- The Hermite detector entry is exactly the double image sum of the
closed Gaussian kernel, not merely its finite Hermite truncation. -/
theorem actual_detector_image_expansion {r L a x y : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) :
    (∑' n, ((r^n * periodize L a n x * periodize L a n y : ℝ) : ℂ)) =
      (a : ℂ) * ∑' jk : ℤ × ℤ,
        closedGaussianKernel r (x+(jk.1:ℝ)*L) (y+(jk.2:ℝ)*L) := by
  let F := fun (n : ℕ) (jk : ℤ × ℤ) =>
    ((r^n * oscillator n (x+(jk.1:ℝ)*L) * oscillator n (y+(jk.2:ℝ)*L) : ℝ) : ℂ)
  have HF : Summable (Function.uncurry F) := by
    apply Summable.of_norm
    convert absoluteDetectorFubini hr hr' hL hx hy using 1
    funext z
    simp only [Function.uncurry, F, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg hr.le]
  have HX (n : ℕ) : Summable (fun j : ℤ => oscillator n (x+(j:ℝ)*L)) := by
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using periodized_samples_absolutely_summable hL hx n
  have HY (n : ℕ) : Summable (fun k : ℤ => oscillator n (y+(k:ℝ)*L)) := by
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using periodized_samples_absolutely_summable hL hy n
  have Hrow (n : ℕ) : (∑' jk, F n jk) =
      (((r^n * (∑' j : ℤ, oscillator n (x+(j:ℝ)*L)) *
        (∑' k : ℤ, oscillator n (y+(k:ℝ)*L))) : ℝ) : ℂ) := by
    have HN : Summable (F n) := HF.prod_factor n
    rw [HN.tsum_prod]
    simp only [F, Complex.ofReal_mul, tsum_mul_left, tsum_mul_right]
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum]
  have HE (n : ℕ) : ((r^n * periodize L a n x * periodize L a n y : ℝ) : ℂ) =
       (a : ℂ) * ∑' jk, F n jk := by
    rw [Hrow, ← Complex.ofReal_mul]
    congr 1
    unfold periodize
    nth_rw 3 [← Real.sq_sqrt ha]
    ring
  simp_rw [HE, tsum_mul_left]
  congr 1
  rw [← Summable.tsum_comm' HF HF.prod_factor HF.prod_symm.prod_factor]
  apply tsum_congr
  intro jk
  simpa only [F, Complex.ofReal_mul, Complex.ofReal_pow] using
    actual_normalized_mehler_kernel hr hr' (x+(jk.1:ℝ)*L) (y+(jk.2:ℝ)*L)

#print axioms actual_detector_image_expansion
#print axioms absoluteDetectorFubini
end
end LLLCharge
