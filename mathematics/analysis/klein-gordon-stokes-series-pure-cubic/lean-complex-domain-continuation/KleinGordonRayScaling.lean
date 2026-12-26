import KleinGordonCommonRayFamily

open scoped ENNReal NNReal Convolution
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

noncomputable def scaleRay (f : ℝ→Wiener) (τ : ℝ) : ℝ→Wiener := fun t=>(τ:ℂ) • f (τ*t)

theorem scaleRay_causal (f : ℝ→Wiener) (hfc : Causal f) (τ : ℝ) (hτ : 0<τ) :
    Causal (scaleRay f τ) := by
  intro t ht
  rw [scaleRay,hfc _ (mul_neg_of_pos_of_neg hτ ht),smul_zero]

/-- Exact change of real-ray parameter in every genuine convolution
fold, including its measure scaling. -/
theorem rayFold_scale (f : ℝ→Wiener) (hfc : Causal f) (τ : ℝ) (hτ : 0<τ) (j : ℕ) :
    ∀ t≥0,rayFold (scaleRay f τ) j t=(τ:ℂ) • rayFold f j (τ*t) := by
  induction j with
  | zero => intro t ht;simp [rayFold]
  | succ j ih =>
    cases j with
    | zero => intro t ht;rfl
    | succ j =>
      intro t ht
      change rayConv (scaleRay f τ) (rayFold (scaleRay f τ) (j+1)) t=(τ:ℂ) • rayConv f (rayFold f (j+1)) (τ*t)
      have hgC := scaleRay_causal f hfc τ hτ
      rw [rayConv_interval _ _ hgC (rayFold_causal (scaleRay f τ) hgC _) t ht,
        rayConv_interval _ _ hfc (rayFold_causal f hfc _) (τ*t) (mul_nonneg hτ.le ht)]
      let H : ℝ→Wiener := fun s=>wienerConvolution (f s) (rayFold f (j+1) (τ*t-s))
      have he : (∫ s in 0..t,wienerConvolution (scaleRay f τ s) (rayFold (scaleRay f τ) (j+1) (t-s)))=
        ∫ s in 0..t,((τ:ℂ)*(τ:ℂ)) • H (τ*s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        change wienerConvolution ((τ:ℂ) • f (τ*s)) (rayFold (scaleRay f τ) (j+1) (t-s))=((τ:ℂ)*(τ:ℂ)) • wienerConvolution (f (τ*s)) (rayFold f (j+1) (τ*t-τ*s))
        rw [ih (t-s) (sub_nonneg.mpr hs.2),wienerConvolution_smul_left,wienerConvolution_smul_right,smul_smul,
          show τ*(t-s)=τ*t-τ*s by ring]
      rw [he,intervalIntegral.integral_smul]
      have hcomp : τ • (∫ s in 0..t,H (τ*s))=∫ s in 0..(τ*t),H s := by
        simpa only [mul_zero] using (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=t) H τ)
      rw [←hcomp]
      let V : Wiener := ∫ s in 0..t,H (τ*s)
      change ((τ:ℂ)*(τ:ℂ)) • V=(τ:ℂ) • ((τ:ℂ) • V)
      exact (smul_smul _ _ _).symm

theorem rayNonlinear_scale (c : ℕ→ℂ) (f : ℝ→Wiener) (hfc : Causal f) (τ : ℝ) (hτ : 0<τ)
    (t : ℝ) (ht : 0≤t) (hs : Summable (fun n=>‖c n • rayFold f (n+3) (τ*t)‖)) :
    rayNonlinear c (scaleRay f τ) t=(τ:ℂ) • rayNonlinear c f (τ*t) := by
  unfold rayNonlinear
  change (∑' n,c n • rayFold (scaleRay f τ) (n+3) t)=
    (ContinuousLinearMap.lsmul ℂ ℂ (τ:ℂ) : Wiener→L[ℂ] Wiener) (∑' n,c n • rayFold f (n+3) (τ*t))
  rw [ContinuousLinearMap.map_tsum _ hs.of_norm]
  apply tsum_congr
  intro n
  change c n • rayFold (scaleRay f τ) (n+3) t=(τ:ℂ) • (c n • rayFold f (n+3) (τ*t))
  rw [rayFold_scale f hfc τ hτ _ t ht,smul_smul,smul_smul,mul_comm]

/-- Rescaling a real ray preserves the complete nonlinear germ solution.
Uniqueness therefore makes the canonical families at proportional directions
compatible, rather than merely separately existing. -/
theorem actualGermRay_scale (c : ℕ→ℂ) (p : ℂ) (f : ℝ→Wiener) (hf : ActualGermRay c p f)
    (τ : ℝ) (hτ : 0<τ) : ActualGermRay c (p*(τ:ℂ)) (scaleRay f τ) := by
  obtain ⟨hfc,hfo,hcont,⟨a,ha,hseed⟩,hs,he⟩ := hf
  refine ⟨scaleRay_causal f hfc τ hτ,?_,?_,?_,?_,?_⟩
  · intro t n hn
    rw [scaleRay,lp.coeFn_smul,Pi.smul_apply,hfo (τ*t) n hn,smul_zero]
  · apply continuousOn_const.smul
    exact hcont.comp ((continuous_const.mul continuous_id).continuousOn) (fun t ht=>mul_nonneg hτ.le ht)
  · refine ⟨a/τ,by positivity,?_⟩
    intro t ht
    have hts : τ*t∈Icc 0 a := ⟨mul_nonneg hτ.le ht.1,by
      have h := (le_div_iff₀ hτ).1 ht.2
      simpa [mul_comm] using h⟩
    rw [scaleRay,hseed _ hts,smul_smul,mul_comm (τ:ℂ)]
    congr 2
    push_cast
    ring
  · intro t ht
    have hsum := hs (τ*t) (mul_nonneg hτ.le ht)
    apply (hsum.mul_left ‖(τ:ℂ)‖).of_nonneg_of_le (fun _=>norm_nonneg _)
    intro n
    rw [rayFold_scale f hfc τ hτ _ t ht,smul_smul,mul_comm (shiftedOddCoefficient c n),←smul_smul,norm_smul]
  · intro t ht n
    rw [rayNonlinear_scale (shiftedOddCoefficient c) f hfc τ hτ t ht (hs (τ*t) (mul_nonneg hτ.le ht)),scaleRay,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply]
    change ((p*(τ:ℂ)*(t:ℂ))^2-((n:ℂ)^2-1))*((τ:ℂ)*f (τ*t) n)=(τ:ℂ)*rayNonlinear (shiftedOddCoefficient c) f (τ*t) n
    rw [show p*(τ:ℂ)*(t:ℂ)=p*((τ*t:ℝ):ℂ) by push_cast;ring,←mul_assoc,mul_comm _ (τ:ℂ),mul_assoc,he (τ*t) (mul_nonneg hτ.le ht) n]

end KGActual
#print axioms KGActual.rayFold_scale
#print axioms KGActual.actualGermRay_scale
