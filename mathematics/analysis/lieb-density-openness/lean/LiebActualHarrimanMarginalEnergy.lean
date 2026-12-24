import LiebActualHarrimanDerivativeIdentity

/-! The actual one-dimensional marginal Sobolev bound and its use in the
Harriman phase energy. Supplied differentiable representative; the
Sobolev passage uses the usual H¹ one-dimensional approximation. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_marginal_square_sup_bound
    (a da : ℝ→ℝ) (m : ℝ) (hMass : (∫ t,(a t)^2)=m)
    (ha : MemLp a 2) (hd : MemLp da 2) (hD : ∀ t,HasDerivAt a (da t) t) (t : ℝ) :
    (a t)^2≤2*Real.sqrt m*Real.sqrt (∫ z,(da z)^2) := by
  have hAI : Integrable (fun z=>(a z)^2) := by simpa only [pow_two,Pi.mul_apply] using ha.integrable_mul ha
  have hAD : Integrable (fun z=>a z*da z) := by simpa only [Pi.mul_apply] using ha.integrable_mul hd
  have hD' (z) : HasDerivAt (fun z=>(a z)^2) (2*a z*da z) z := by
    convert (hD z).pow 2 using 1 <;> ring
  have hADI : Integrable (fun z=>2*a z*da z) := by
    convert hAD.const_mul 2 using 1
    funext z; ring
  have hZero : Tendsto (fun z=>(a z)^2) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=t) (fun z _=>hD' z) hADI.integrableOn hAI.integrableOn
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto' (a:=t) (fun z _=>hD' z) hADI.integrableOn hZero
  rw [sub_zero] at hFTC
  have hAbsI : Integrable (fun z=>2*(|a z| * |da z|)) := by
    simpa only [Real.norm_eq_abs,abs_mul] using (hAD.norm.const_mul 2)
  have h1 : (∫ z in Iic t,2*a z*da z)≤∫ z in Iic t,2*(|a z| * |da z|) := by
    apply integral_mono hADI.integrableOn hAbsI.integrableOn
    intro z
    have hh := le_abs_self (a z*da z)
    rw [abs_mul] at hh
    linarith only [hh,show 2*a z*da z=2*(a z*da z) by ring]
  have h2 := setIntegral_le_integral (s:=Iic t) hAbsI
    (Filter.Eventually.of_forall fun z=>mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hA : MemLp (fun z=>|a z|) (ENNReal.ofReal 2) := by
    simpa only [Real.norm_eq_abs,ENNReal.ofReal_ofNat] using ha.norm
  have hDa : MemLp (fun z=>|da z|) (ENNReal.ofReal 2) := by
    simpa only [Real.norm_eq_abs,ENNReal.ofReal_ofNat] using hd.norm
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun z=>abs_nonneg (a z)) (Filter.Eventually.of_forall fun z=>abs_nonneg (da z)) hA hDa
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,sq_abs,hMass] at hCS
  simp_rw [integral_const_mul] at h1 h2
  linarith only [hFTC,h1,h2,hCS]

theorem actual_harriman_phase_derivative_energy
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (hMass : (∫ t,(a t)^2)=m)
    (ha : MemLp a 2) (hd : MemLp da 2) (hD : ∀ t,HasDerivAt a (da t) t)
    (f : ℝ×Y→ℝ) (hFm : Measurable f)
    (hf : Integrable (fun x=>(f x)^2) (volume.prod ν))
    (hFMass : (∫ x,(f x)^2 ∂(volume.prod ν))=m) :
    Integrable (fun x : ℝ×Y=>(f x)^2*((a x.1)^2/m)^2) (volume.prod ν) ∧
    (∫ x : ℝ×Y,(f x)^2*((a x.1)^2/m)^2 ∂(volume.prod ν))≤
      4*(∫ t,(da t)^2) := by
  let K := ∫ t,(da t)^2
  have hK : 0≤K := integral_nonneg fun t=>sq_nonneg _
  have hA : Continuous a := continuous_iff_continuousAt.mpr fun t=>(hD t).continuousAt
  have hBound (x : ℝ×Y) : ((a x.1)^2/m)^2≤4*K/m := by
    have hh := actual_marginal_square_sup_bound a da m hMass ha hd hD x.1
    have hSq := (sq_le_sq₀ (sq_nonneg (a x.1)) (by positivity : 0≤2*Real.sqrt m*Real.sqrt K)).mpr hh
    rw [mul_pow,mul_pow,Real.sq_sqrt hm.le,Real.sq_sqrt hK] at hSq
    change ((a x.1)^2)^2 ≤ 2^2*m*K at hSq
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hm) hm).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hSq hm.le]
  have hI : Integrable (fun x : ℝ×Y=>(f x)^2*((a x.1)^2/m)^2) (volume.prod ν) := by
    apply (hf.mul_const (4*K/m)).mono'
    · exact ((hFm.pow_const 2).mul ((((hA.measurable.comp measurable_fst).pow_const 2).div_const m).pow_const 2)).aestronglyMeasurable
    · filter_upwards [] with x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hBound x) (sq_nonneg _)
  refine ⟨hI,?_⟩
  have h := integral_mono hI (hf.mul_const (4*K/m))
    (fun x=>mul_le_mul_of_nonneg_left (hBound x) (sq_nonneg _))
  rw [integral_mul_const,hFMass] at h
  have hCancel : m*(4*K/m)=4*K := by field_simp [hm.ne']
  exact h.trans_eq hCancel

#print axioms actual_marginal_square_sup_bound
#print axioms actual_harriman_phase_derivative_energy
end
end LiebFiniteSpinSewing
