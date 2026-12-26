import KleinGordonSegmentIntegral

open scoped ENNReal NNReal
open Finset MeasureTheory intervalIntegral
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem toWiener_zero : toWiener 0=0 := by ext n;rfl

theorem toWiener_sum {ι : Type*} (s : Finset ι) (f : ι→Fourier) :
    toWiener (∑ i∈s,f i)=∑ i∈s,toWiener (f i) := by
  ext n
  simp [toWiener_apply]
  exact Finsupp.finset_sum_apply s (fun i => (f i : ℤ →₀ ℂ)) n

theorem toWiener_scalar (a : ℂ) (p : Fourier) : toWiener (scalarFourier a*p)=a • toWiener p := by
  ext n
  exact scalarFourier_apply_mul a p n

noncomputable def wienerTaylor (U : ℕ→Fourier) (z : ℂ) : Wiener := ∑' m,z^m • toWiener (U m)

theorem wienerSeries_sum_eq_taylor (U : ℕ→Fourier) (z : ℂ) : (wienerSeries U).sum z=wienerTaylor U z := by
  unfold FormalMultilinearSeries.sum wienerTaylor
  apply tsum_congr
  intro m
  simp [wienerSeries,ContinuousMultilinearMap.mkPiRing_apply]

theorem taylor_norm_summable_le (U : ℕ→Fourier) (r : ℝ) (z : ℂ)
    (h : ‖z‖≤r) (hU : Summable (fun m=>fourierL1 (U m)*r^m)) :
    Summable (fun m=>‖z^m • toWiener (U m)‖) := by
  apply hU.of_nonneg_of_le (fun _=>norm_nonneg _) 
  intro m
  rw [norm_smul,norm_pow,toWiener_norm,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (fourierL1_nonneg _)

noncomputable def segmentTerm (U V : ℕ→Fourier) (z : ℂ) (p : ℕ×ℕ) (t : ℝ) : Wiener :=
    (t^p.1*(1-t)^p.2) • (z^(p.1+p.2+1) • toWiener (U p.1*V p.2))

noncomputable def segmentIntegral (U V : ℕ→Fourier) (z : ℂ) : Wiener :=
  ∫ t : ℝ in 0..1,z • wienerConvolution (wienerTaylor U ((t:ℂ)*z)) (wienerTaylor V (((1-t:ℝ):ℂ)*z))

theorem segmentTerm_product (U V : ℕ→Fourier) (z : ℂ) (p : ℕ×ℕ) (t : ℝ) :
    segmentTerm U V z p t=z • wienerConvolution ((((t:ℂ)*z)^p.1) • toWiener (U p.1))
      (((((1-t:ℝ):ℂ)*z)^p.2) • toWiener (V p.2)) := by
  rw [wienerConvolution_smul_left,wienerConvolution_smul_right,wienerConvolution_finite]
  unfold segmentTerm
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,smul_smul,smul_smul]
  congr 1
  push_cast
  rw [mul_pow,mul_pow,pow_add,pow_succ]
  simp only [pow_add,pow_zero,one_mul]
  ac_rfl

theorem segmentTerm_norm_bound (U V : ℕ→Fourier) (z : ℂ) (p : ℕ×ℕ) (t : ℝ)
    (ht : 0≤t) (ht1 : t≤1) : ‖segmentTerm U V z p t‖≤
      ‖z‖*(fourierL1 (U p.1)*‖z‖^p.1)*(fourierL1 (V p.2)*‖z‖^p.2) := by
  unfold segmentTerm
  have hnon : 0≤t^p.1*(1-t)^p.2 := mul_nonneg (pow_nonneg ht _) (pow_nonneg (by linarith : 0≤1-t) _)
  rw [norm_smul,norm_smul,norm_pow,toWiener_norm,Real.norm_eq_abs,abs_of_nonneg hnon]
  have h₁ : t^p.1≤1 := by simpa using pow_le_pow_left₀ ht ht1 p.1
  have h₂ : (1-t)^p.2≤1 := by simpa using pow_le_pow_left₀ (by linarith : 0≤1-t) (by linarith : 1-t≤1) p.2
  have hp : t^p.1*(1-t)^p.2≤1 := by
    simpa using mul_le_mul h₁ h₂ (pow_nonneg (by linarith : 0≤1-t) _) (by norm_num : 0≤(1:ℝ))
  refine (mul_le_mul hp (mul_le_mul_of_nonneg_left (fourierL1_mul_le _ _) (by positivity)) (mul_nonneg (pow_nonneg (norm_nonneg z) _) (fourierL1_nonneg _)) (by norm_num)).trans_eq ?_
  rw [one_mul,pow_succ,pow_add]
  ring

theorem segmentTerm_integral (U V : ℕ→Fourier) (z : ℂ) (p : ℕ×ℕ) :
    (∫ t : ℝ in 0..1,segmentTerm U V z p t)=
      z^(p.1+p.2+1) • toWiener (scalarFourier (((p.1.factorial:ℂ)*(p.2.factorial:ℂ))/((p.1+p.2+1).factorial:ℂ)) * U p.1 * V p.2) := by
  unfold segmentTerm
  rw [intervalIntegral.integral_smul_const,beta_integral_nat]
  rw [mul_assoc,toWiener_scalar,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,smul_smul]
  congr 1
  push_cast
  ring

/-- Actual Bochner straight-segment convolution equals the full factorial
Borel coefficient convolution on every disk where both input Taylor norm
series converge absolutely. The proof sums every monomial pair and exchanges
the integral using an explicit summable global norm majorant. -/
theorem analytic_borel_convolution_eq_segment (U V : ℕ→Fourier) (z : ℂ)
    (hU : Summable (fun m=>fourierL1 (U m)*‖z‖^m)) (hV : Summable (fun m=>fourierL1 (V m)*‖z‖^m)) :
    wienerTaylor (borelConvolution U V) z=segmentIntegral U V z := by
  let a : ℕ→ℝ := fun m=>fourierL1 (U m)*‖z‖^m
  let b : ℕ→ℝ := fun m=>fourierL1 (V m)*‖z‖^m
  let bound : ℕ×ℕ→ℝ := fun p=>‖z‖*a p.1*b p.2
  have hbound : Summable bound := by
    simp only [bound,mul_assoc]
    exact (summable_norm_prod hU hV (fun _=>mul_nonneg (fourierL1_nonneg _) (by positivity)) (fun _=>mul_nonneg (fourierL1_nonneg _) (by positivity))).mul_left ‖z‖
  have hlim (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
      HasSum (fun p=>segmentTerm U V z p t)
        (z • wienerConvolution (wienerTaylor U ((t:ℂ)*z)) (wienerTaylor V (((1-t:ℝ):ℂ)*z))) := by
    have ht' : ‖(t:ℂ)*z‖≤‖z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_right ht1 (norm_nonneg z)).trans_eq (one_mul _)
    have ht'' : ‖((1-t:ℝ):ℂ)*z‖≤‖z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-t)]
      exact (mul_le_mul_of_nonneg_right (by linarith : 1-t≤1) (norm_nonneg z)).trans_eq (one_mul _)
    have hh := wienerConvolution_hasSum_prod _ _ (taylor_norm_summable_le U ‖z‖ _ ht' hU) (taylor_norm_summable_le V ‖z‖ _ ht'' hV)
    have hh' := (ContinuousLinearMap.lsmul ℂ ℂ z : Wiener →L[ℂ] Wiener).hasSum hh
    convert hh' using 1
    funext p
    exact segmentTerm_product U V z p t
  have hs : HasSum (fun p=>∫ t : ℝ in 0..1,segmentTerm U V z p t) (segmentIntegral U V z) := by
    unfold segmentIntegral
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun p : ℕ×ℕ=>fun _=>bound p)
    · intro p
      apply Continuous.aestronglyMeasurable
      unfold segmentTerm
      fun_prop
    · intro p
      apply ae_of_all
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact segmentTerm_norm_bound U V z p t ht.1.le ht.2
    · exact ae_of_all _ (fun _ _=>hbound)
    · exact intervalIntegral.intervalIntegrable_const
    · apply ae_of_all
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact hlim t ht.1.le ht.2
  have hg := wiener_hasSum_antidiagonal _ hs
  have hterm (m : ℕ) : (∑ p∈Finset.antidiagonal m,∫ t : ℝ in 0..1,segmentTerm U V z p t)=
      z^(m+1) • toWiener (borelConvolution U V (m+1)) := by
    rw [borelConvolution,Nat.add_sub_cancel,toWiener_sum,Finset.smul_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>∫ t : ℝ in 0..1,segmentTerm U V z (i,j) t)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [segmentTerm_integral]
    have him : i≤m := by have := Finset.mem_range.mp hi;omega
    rw [show i+(m-i)+1=m+1 by omega]
  have hg' : HasSum (fun m=>z^(m+1) • toWiener (borelConvolution U V (m+1))) (segmentIntegral U V z) := by
    simpa only [hterm] using hg
  let f : ℕ→Wiener := fun m=>z^m • toWiener (borelConvolution U V m)
  have hf : Summable f := (summable_nat_add_iff 1).mp hg'.summable
  have h0 : f 0=0 := by simp [f,borelConvolution,toWiener_zero]
  have hh := hf.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h0,zero_add] at hh
  change (∑' m,f m)=segmentIntegral U V z
  exact hh.symm.trans hg'.tsum_eq

end KGActual

#print axioms KGActual.analytic_borel_convolution_eq_segment
