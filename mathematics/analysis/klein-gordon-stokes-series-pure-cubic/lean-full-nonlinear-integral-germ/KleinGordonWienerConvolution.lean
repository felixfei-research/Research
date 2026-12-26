import KleinGordonWienerEquation

open scoped ENNReal NNReal
open Finset
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem wiener_summable (p : Wiener) : Summable (fun n : ℤ=>‖p n‖) := by
  have h := (memℓp_gen_iff (p:=(1:ℝ≥0∞)) (by simp)).mp (lp.memℓp p)
  simpa using h

theorem wiener_norm_eq (p : Wiener) : ‖p‖=∑' n,‖p n‖ := by
  rw [lp.norm_eq_tsum_rpow (p:=(1:ℝ≥0∞)) (by simp)]
  simp

noncomputable def wienerShift (k : ℤ) (p : Wiener) : Wiener := ⟨fun n=>p (n-k),by
  apply (memℓp_gen_iff (p:=(1:ℝ≥0∞)) (by simp)).mpr
  simpa using (Equiv.subRight k).summable_iff.mpr (wiener_summable p)⟩

theorem wienerShift_apply (k : ℤ) (p : Wiener) (n : ℤ) : wienerShift k p n=p (n-k) := rfl

theorem wienerShift_norm (k : ℤ) (p : Wiener) : ‖wienerShift k p‖=‖p‖ := by
  rw [wiener_norm_eq,wiener_norm_eq]
  exact (Equiv.subRight k).tsum_eq (fun n=>‖p n‖)

theorem wienerShift_add (k : ℤ) (p q : Wiener) : wienerShift k (p+q)=wienerShift k p+wienerShift k q := by
  ext n;rfl

theorem wienerShift_smul (k : ℤ) (a : ℂ) (p : Wiener) : wienerShift k (a • p)=a • wienerShift k p := by
  ext n;rfl

noncomputable def wienerConvolutionTerm (p q : Wiener) (k : ℤ) : Wiener := p k • wienerShift k q

theorem wienerConvolutionTerm_norm (p q : Wiener) (k : ℤ) : ‖wienerConvolutionTerm p q k‖=‖p k‖*‖q‖ := by
  rw [wienerConvolutionTerm,norm_smul,wienerShift_norm]

theorem wienerConvolutionTerm_norm_summable (p q : Wiener) : Summable (fun k=>‖wienerConvolutionTerm p q k‖) := by
  simpa only [wienerConvolutionTerm_norm] using (wiener_summable p).mul_right ‖q‖

/-- Honest ℓ¹ Fourier convolution, defined by an absolutely convergent sum of
translated vectors in the complete Wiener space. -/
noncomputable def wienerConvolution (p q : Wiener) : Wiener := ∑' k,wienerConvolutionTerm p q k

theorem wienerConvolution_norm_le (p q : Wiener) : ‖wienerConvolution p q‖≤‖p‖*‖q‖ := by
  unfold wienerConvolution
  refine (norm_tsum_le_tsum_norm (wienerConvolutionTerm_norm_summable p q)).trans_eq ?_
  simp only [wienerConvolutionTerm_norm,tsum_mul_right,←wiener_norm_eq]

theorem wienerConvolution_apply (p q : Wiener) (n : ℤ) :
    wienerConvolution p q n=∑' k,p k*q (n-k) := by
  change wienerCoordinate n (wienerConvolution p q)=_
  rw [wienerConvolution,(wienerCoordinate n).map_tsum (wienerConvolutionTerm_norm_summable p q).of_norm]
  apply tsum_congr
  intro k
  rfl

theorem wienerConvolution_apply_summable (p q : Wiener) (n : ℤ) : Summable (fun k=>p k*q (n-k)) := by
  have h := (wienerCoordinate n).hasSum (wienerConvolutionTerm_norm_summable p q).of_norm.hasSum
  exact h.summable

theorem wienerConvolution_add_left (p q r : Wiener) : wienerConvolution (p+q) r=wienerConvolution p r+wienerConvolution q r := by
  ext n
  change wienerConvolution (p+q) r n=wienerConvolution p r n+wienerConvolution q r n
  rw [wienerConvolution_apply,wienerConvolution_apply,wienerConvolution_apply]
  simp only [lp.coeFn_add,Pi.add_apply,add_mul]
  exact (wienerConvolution_apply_summable p r n).tsum_add (wienerConvolution_apply_summable q r n)

theorem wienerConvolution_add_right (p q r : Wiener) : wienerConvolution p (q+r)=wienerConvolution p q+wienerConvolution p r := by
  ext n
  change wienerConvolution p (q+r) n=wienerConvolution p q n+wienerConvolution p r n
  rw [wienerConvolution_apply,wienerConvolution_apply,wienerConvolution_apply]
  simp only [lp.coeFn_add,Pi.add_apply,mul_add]
  exact (wienerConvolution_apply_summable p q n).tsum_add (wienerConvolution_apply_summable p r n)

theorem wienerConvolution_smul_left (a : ℂ) (p q : Wiener) : wienerConvolution (a • p) q=a • wienerConvolution p q := by
  ext n
  change wienerConvolution (a • p) q n=a*wienerConvolution p q n
  rw [wienerConvolution_apply,wienerConvolution_apply]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

theorem wienerConvolution_smul_right (a : ℂ) (p q : Wiener) : wienerConvolution p (a • q)=a • wienerConvolution p q := by
  ext n
  change wienerConvolution p (a • q) n=a*wienerConvolution p q n
  rw [wienerConvolution_apply,wienerConvolution_apply]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,←mul_assoc]
  simp only [mul_comm _ a,mul_assoc,tsum_mul_left]

noncomputable def wienerConvolutionLinear : Wiener →ₗ[ℂ] Wiener →ₗ[ℂ] Wiener :=
  { toFun := fun p=>
      { toFun := wienerConvolution p
        map_add' := wienerConvolution_add_right p
        map_smul' := fun a q=>wienerConvolution_smul_right a p q }
    map_add' := fun p q=>by
      apply LinearMap.ext
      intro r
      exact wienerConvolution_add_left p q r
    map_smul' := fun a p=>by
      apply LinearMap.ext
      intro q
      exact wienerConvolution_smul_left a p q }

noncomputable def wienerConvolutionCLM : Wiener →L[ℂ] Wiener →L[ℂ] Wiener :=
  wienerConvolutionLinear.mkContinuous₂ 1 (fun p q=>by simpa using wienerConvolution_norm_le p q)

theorem wienerConvolutionCLM_apply (p q : Wiener) : wienerConvolutionCLM p q=wienerConvolution p q := rfl

theorem wienerConvolution_finite (p q : Fourier) :
    wienerConvolution (toWiener p) (toWiener q)=toWiener (p*q) := by
  ext n
  change wienerConvolution (toWiener p) (toWiener q) n=(p*q) n
  rw [wienerConvolution_apply]
  simp only [toWiener_apply]
  rw [tsum_eq_sum (s:=p.support) (fun k hk=>by rw [Finsupp.notMem_support_iff.mp hk,zero_mul]),AddMonoidAlgebra.mul_apply]
  change _ = ∑ k∈p.support, q.sum (fun l z=>if k+l=n then p k*z else 0)
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finsupp.sum_eq_single (n-k)]
  · rw [if_pos (by omega)]
  · intro b hb hbn
    rw [if_neg (by omega)]
  · intro hz
    simp

end KGActual

#print axioms KGActual.wienerConvolution_norm_le
#print axioms KGActual.wienerConvolutionCLM_apply
#print axioms KGActual.wienerConvolution_finite
