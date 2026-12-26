import KleinGordonTailSplit

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter intervalIntegral
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- For causal inputs the actual real-line Bochner convolution is the
finite Volterra integral. Endpoints are harmless for Lebesgue measure. -/
theorem rayConv_interval (f g : ℝ→Wiener) (hf : Causal f) (hg : Causal g) (t : ℝ) (ht : 0≤t) :
    rayConv f g t=∫ s in 0..t,wienerConvolution (f s) (g (t-s)) := by
  rw [rayConv_apply,intervalIntegral.integral_of_le ht,←integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  change wienerConvolution (f s) (g (t-s))=0
  by_cases h : s<0
  · rw [hf s h,wienerConvolution_zero_left]
  · have hst : t<s := by
      by_contra! hv
      exact hs ⟨le_of_not_gt h,hv⟩
    rw [hg (t-s) (by linarith),wienerConvolution_zero_right]

theorem rayFold_factorial_bound (f : ℝ→Wiener) (hf : BoundedIntegrable f) (hc : Causal f)
    (B T : ℝ) (hB : 0≤B) (hb : ∀ t∈Icc 0 T, ‖f t‖≤B) (n : ℕ) :
    ∀ t∈Icc 0 T, ‖rayFold f (n+1) t‖≤B^(n+1)*t^n/(n.factorial:ℝ) := by
  induction n with
  | zero =>
    intro t ht
    simpa [rayFold] using hb t ht
  | succ n ih =>
    intro t ht
    change ‖rayConv f (rayFold f (n+1)) t‖≤B^(n+1+1)*t^(n+1)/((n+1).factorial:ℝ)
    rw [rayConv_interval _ _ hc (rayFold_causal f hc _) t ht.1]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hi : Integrable (fun s=>wienerConvolution (f s) (rayFold f (n+1) (t-s))) :=
      boundedIntegrable_convolution_exists wienerConvolutionCLM hf (rayFold_boundedIntegrable f hf _) t
    have hm : IntervalIntegrable (fun s : ℝ=>B^(n+1+1)*(t-s)^n/(n.factorial:ℝ)) volume 0 t := by
      apply Continuous.intervalIntegrable
      fun_prop
    calc
      _ ≤ ∫ s in 0..t,B^(n+1+1)*(t-s)^n/(n.factorial:ℝ) := by
        apply intervalIntegral.integral_mono_on ht.1 hi.norm.intervalIntegrable hm
        intro s hs
        refine (wienerConvolution_norm_le _ _).trans ?_
        have hsT : s∈Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
        have htsT : t-s∈Icc 0 T := ⟨by linarith [hs.2],by linarith [hs.1,ht.2]⟩
        calc
          _ ≤ B*(B^(n+1)*(t-s)^n/(n.factorial:ℝ)) :=
            mul_le_mul (hb s hsT) (ih (t-s) htsT) (norm_nonneg _) hB
          _ = _ := by ring
      _ = _ := by
        have hcomp : (∫ s in 0..t, B^(n+1+1)*(t-s)^n/(n.factorial:ℝ)) =
            ∫ s in 0..t,B^(n+1+1)*s^n/(n.factorial:ℝ) := by
          simpa using (intervalIntegral.integral_comp_sub_left
            (a:=0) (b:=t) (fun s:ℝ=>B^(n+1+1)*s^n/(n.factorial:ℝ)) t)
        rw [hcomp,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
          zero_pow (by omega : n+1≠0),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        rw [mul_div_assoc,div_div,←mul_div_assoc]

end KGActual

#print axioms KGActual.rayConv_interval
#print axioms KGActual.rayFold_factorial_bound
