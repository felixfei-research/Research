import GinibreBulkProjectionExact

open MeasureTheory Polynomial
open scoped SchwartzMap ContDiff Real InnerProductSpace ComplexConjugate

namespace GinibreWall

noncomputable def bulkLowerCore (N y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  bulkD f + y₀ • f + N⁻¹ • bulkWeightX f

noncomputable def bulkRaiseCore (N y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  -bulkD f + y₀ • f + N⁻¹ • bulkWeightX f

lemma bulkLowerCore_apply (N y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bulkLowerCore N y₀ f x = deriv f x + (bulkChart N y₀ x : ℝ) • f x := by
  unfold bulkLowerCore bulkChart
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, bulkD_apply,
    bulkWeightX_apply, Complex.real_smul]
  push_cast
  ring

lemma bulkRaiseCore_apply (N y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bulkRaiseCore N y₀ f x = -deriv f x + (bulkChart N y₀ x : ℝ) • f x := by
  unfold bulkRaiseCore bulkChart
  simp only [SchwartzMap.add_apply, SchwartzMap.neg_apply, SchwartzMap.smul_apply, bulkD_apply,
    bulkWeightX_apply, Complex.real_smul]
  push_cast
  ring

lemma bulkRawMode_deriv_local (N : ℝ) (hN : 0 < N) (y₀ x : ℝ) (k : ℕ) :
    deriv (bulkRawMode N y₀ k) x =
      ((herm k).derivative.eval (sN N * bulkChart N y₀ x) * (sN N/N)) *
        bulkChartGaussian N y₀ x - bulkChart N y₀ x * bulkRawMode N y₀ k x := by
  let b := bulkChart N y₀
  have hb : HasDerivAt b N⁻¹ x := by
    change HasDerivAt (fun t : ℝ => y₀+t/N) N⁻¹ x
    simpa only [Pi.add_apply,id_eq,zero_add,one_div] using
      (hasDerivAt_const x y₀).add ((hasDerivAt_id x).div_const N)
  have hP := ((herm k).hasDerivAt (sN N*b x)).comp x (hb.const_mul (sN N))
  have hG : HasDerivAt (bulkChartGaussian N y₀) (-b x * bulkChartGaussian N y₀ x) x := by
    convert (((hb.pow 2).const_mul (-N)).div_const 2).exp using 1
    simp only [bulkChartGaussian, show bulkChart N y₀ = b from rfl, Pi.pow_apply, Nat.reduceSub, pow_one]
    let z := b x
    change -z * Real.exp (-N*z^2/2) =
      Real.exp (-N*z^2/2) * (-N * ((2 : ℝ) * z * N⁻¹) / 2)
    rw [show -N * ((2:ℝ)*z*N⁻¹)/2 = -z by field_simp [hN.ne']]
    ring
  have h := (hP.mul hG).deriv
  change deriv (bulkRawMode N y₀ k) x = _ at h
  rw [h]
  simp only [bulkRawMode,Function.comp_apply,b]
  ring

lemma bulkRawMode_lower (N : ℝ) (hN : 0 < N) (y₀ x : ℝ) (k : ℕ) :
    deriv (bulkRawMode N y₀ (k+1)) x + bulkChart N y₀ x * bulkRawMode N y₀ (k+1) x =
      (sN N/N) * (k+1 : ℝ) * bulkRawMode N y₀ k x := by
  rw [bulkRawMode_deriv_local N hN, sub_add_cancel, hermDer]
  simp only [bulkRawMode,eval_mul,eval_C]
  ring

lemma bulkRawMode_lower_zero (N : ℝ) (hN : 0 < N) (y₀ x : ℝ) :
    deriv (bulkRawMode N y₀ 0) x + bulkChart N y₀ x * bulkRawMode N y₀ 0 x = 0 := by
  rw [bulkRawMode_deriv_local N hN, sub_add_cancel]
  simp [herm]

noncomputable def bulkWeightDown (N : ℝ) (k : ℕ) : ℝ := Real.sqrt (2*(k+1 : ℝ)/N)

noncomputable def bulkNormFactor (N : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt N)⁻¹ * ((sN N)⁻¹^k / Real.sqrt (wallNorm N k))

lemma bulkPhysicalSchwartz_value_raw (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) :
    ⇑(bulkPhysicalSchwartz N hN y₀ k) = fun x => ((bulkNormFactor N k * bulkRawMode N y₀ k x : ℝ) : ℂ) := by
  funext x
  rw [bulkPhysicalSchwartz_apply,bulkPhysicalValue_normalization N hN]
  unfold bulkNormFactor bulkHermiteValue pN bulkRawMode bulkChartGaussian bulkGaussian
  push_cast
  ring

lemma bulkNormFactor_succ (N : ℝ) (hN : 0 < N) (k : ℕ) :
    bulkNormFactor N (k+1) * ((sN N/N)*(k+1 : ℝ)) =
      bulkWeightDown N k * bulkNormFactor N k := by
  have hs : 0 < sN N := Real.sqrt_pos.2 (by positivity)
  have hn := wallNorm_pos N hN k
  have hv : wallNorm N (k+1) = ((k+1 : ℝ)/(2*N)) * wallNorm N k := by
    unfold wallNorm
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ (2:ℝ), pow_succ N]
    ring
  have hw : Real.sqrt (wallNorm N (k+1)) =
      Real.sqrt ((k+1 : ℝ)/(2*N)) * Real.sqrt (wallNorm N k) := by
    rw [hv, Real.sqrt_mul (by positivity)]
  have hq : 0 < (k+1 : ℝ)/(2*N) := by positivity
  have hprod : Real.sqrt ((k+1 : ℝ)/(2*N)) * bulkWeightDown N k = (k+1 : ℝ)/N := by
    unfold bulkWeightDown
    rw [← Real.sqrt_mul hq.le]
    rw [show (k+1 : ℝ)/(2*N) * (2*(k+1 : ℝ)/N) = ((k+1 : ℝ)/N)^2 by ring]
    rw [Real.sqrt_sq (by positivity)]
  let q := Real.sqrt ((k+1 : ℝ)/(2*N))
  have hqn : q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  unfold bulkNormFactor
  rw [hw,pow_succ]
  calc
    _ = ((k+1:ℝ)/N/q) * ((Real.sqrt N)⁻¹ * ((sN N)⁻¹^k/Real.sqrt (wallNorm N k))) := by
      change _ = ((k+1:ℝ)/N / Real.sqrt ((k+1 : ℝ)/(2*N))) * _
      field_simp [hs.ne', hN.ne', (Real.sqrt_pos.2 hN).ne',
        (Real.sqrt_pos.2 hn).ne', (Real.sqrt_pos.2 hq).ne']
    _ = _ := by
      rw [← hprod]
      change (q * bulkWeightDown N k / q) * _ = _
      rw [mul_comm q, mul_div_cancel_right₀ _ hqn]

theorem bulkPhysicalSchwartz_lower_succ (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) :
    bulkLowerCore N y₀ (bulkPhysicalSchwartz N hN y₀ (k+1)) =
      bulkWeightDown N k • bulkPhysicalSchwartz N hN y₀ k := by
  have hh := bulkPhysicalSchwartz_value_raw N hN y₀ (k+1)
  have hh' := bulkPhysicalSchwartz_value_raw N hN y₀ k
  have hd : deriv (fun v => ((bulkNormFactor N (k+1) * bulkRawMode N y₀ (k+1) v : ℝ) : ℂ)) =
      fun v => ((bulkNormFactor N (k+1) * deriv (bulkRawMode N y₀ (k+1)) v : ℝ) : ℂ) := by
    funext v
    exact ((((bulkRawMode_smooth N y₀ (k+1)).differentiable (by simp) v).hasDerivAt.const_mul _).ofReal_comp).deriv
  ext v
  rw [bulkLowerCore_apply, SchwartzMap.smul_apply, hh,hh',hd]
  simp only [Complex.real_smul]
  exact_mod_cast (show bulkNormFactor N (k+1) * deriv (bulkRawMode N y₀ (k+1)) v +
    bulkChart N y₀ v * (bulkNormFactor N (k+1) * bulkRawMode N y₀ (k+1) v) =
      bulkWeightDown N k * (bulkNormFactor N k * bulkRawMode N y₀ k v) by
    calc
      _ = bulkNormFactor N (k+1) * (deriv (bulkRawMode N y₀ (k+1)) v +
        bulkChart N y₀ v * bulkRawMode N y₀ (k+1) v) := by ring
      _ = _ := by rw [bulkRawMode_lower N hN y₀ v k, ← mul_assoc, bulkNormFactor_succ N hN]; ring)

theorem bulkPhysicalSchwartz_lower_zero (N : ℝ) (hN : 0 < N) (y₀ : ℝ) :
    bulkLowerCore N y₀ (bulkPhysicalSchwartz N hN y₀ 0) = 0 := by
  have h := bulkPhysicalSchwartz_value_raw N hN y₀ 0
  have hd : deriv (fun x => ((bulkNormFactor N 0 * bulkRawMode N y₀ 0 x : ℝ) : ℂ)) =
    fun x => ((bulkNormFactor N 0 * deriv (bulkRawMode N y₀ 0) x : ℝ) : ℂ) := by
      funext v
      exact ((((bulkRawMode_smooth N y₀ 0).differentiable (by simp) v).hasDerivAt.const_mul _).ofReal_comp).deriv
  ext x
  rw [bulkLowerCore_apply,h,hd]
  simp only [SchwartzMap.zero_apply, Complex.real_smul]
  have hh := congrArg Complex.ofReal (bulkRawMode_lower_zero N hN y₀ x)
  push_cast at hh ⊢
  linear_combination (bulkNormFactor N 0 : ℂ) * hh

lemma bulkRawMode_raise (N : ℝ) (hN : 0 < N) (y₀ x : ℝ) (k : ℕ) :
    -deriv (bulkRawMode N y₀ k) x + bulkChart N y₀ x * bulkRawMode N y₀ k x =
      (sN N/N) * bulkRawMode N y₀ (k+1) x := by
  rw [bulkRawMode_deriv_local N hN]
  unfold bulkRawMode
  rw [show herm (k+1) = X * herm k - derivative (herm k) from rfl]
  simp only [eval_sub,eval_mul,eval_X]
  have hs : (sN N)^2 = 2*N := Real.sq_sqrt (by positivity)
  let b := bulkChart N y₀ x
  let G := bulkChartGaussian N y₀ x
  let p := (herm k).eval (sN N * b)
  let d := (herm k).derivative.eval (sN N * b)
  change -(d*(sN N/N)*G-b*(p*G)) + b*(p*G) = (sN N/N)*((sN N*b*p-d)*G)
  field_simp [hN.ne']
  linear_combination -b*p*G*hs

lemma bulkNormFactor_raise (N : ℝ) (hN : 0 < N) (k : ℕ) :
    bulkNormFactor N k * (sN N/N) = bulkWeightDown N k * bulkNormFactor N (k+1) := by
  have h := bulkNormFactor_succ N hN k
  have hw : 0 < bulkWeightDown N k := Real.sqrt_pos.2 (by positivity)
  have hw2 : (bulkWeightDown N k)^2 = 2*(k+1 : ℝ)/N := Real.sq_sqrt (by positivity)
  have hs : (sN N/N)^2 = 2/N := by
    have h2 : (sN N)^2 = 2*N := Real.sq_sqrt (by positivity)
    rw [div_pow,h2]
    field_simp [hN.ne']
  apply mul_right_cancel₀ hw.ne'
  calc
    _ = (bulkWeightDown N k * bulkNormFactor N k) * (sN N/N) := by ring
    _ = _ := by
      rw [← h]
      have hE : (sN N/N)^2 * (k+1 : ℝ) = (bulkWeightDown N k)^2 := by
        rw [hs,hw2]
        ring
      calc
        _ = bulkNormFactor N (k+1) * ((sN N/N)^2 * (k+1 : ℝ)) := by ring
        _ = _ := by rw [hE]; ring

theorem bulkPhysicalSchwartz_raise (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) :
    bulkRaiseCore N y₀ (bulkPhysicalSchwartz N hN y₀ k) =
      bulkWeightDown N k • bulkPhysicalSchwartz N hN y₀ (k+1) := by
  have hh := bulkPhysicalSchwartz_value_raw N hN y₀ k
  have hh' := bulkPhysicalSchwartz_value_raw N hN y₀ (k+1)
  have hd : deriv (fun v => ((bulkNormFactor N k * bulkRawMode N y₀ k v : ℝ) : ℂ)) =
      fun v => ((bulkNormFactor N k * deriv (bulkRawMode N y₀ k) v : ℝ) : ℂ) := by
    funext v
    exact ((((bulkRawMode_smooth N y₀ k).differentiable (by simp) v).hasDerivAt.const_mul _).ofReal_comp).deriv
  ext v
  rw [bulkRaiseCore_apply, SchwartzMap.smul_apply, hh,hh',hd]
  simp only [Complex.real_smul]
  exact_mod_cast (show -(bulkNormFactor N k * deriv (bulkRawMode N y₀ k) v) +
    bulkChart N y₀ v * (bulkNormFactor N k * bulkRawMode N y₀ k v) =
      bulkWeightDown N k * (bulkNormFactor N (k+1) * bulkRawMode N y₀ (k+1) v) by
    calc
      _ = bulkNormFactor N k * (-deriv (bulkRawMode N y₀ k) v +
        bulkChart N y₀ v * bulkRawMode N y₀ k v) := by ring
      _ = _ := by rw [bulkRawMode_raise N hN y₀ v k, ← mul_assoc, bulkNormFactor_raise N hN]; ring)

#print axioms bulkPhysicalSchwartz_lower_succ
#print axioms bulkPhysicalSchwartz_lower_zero
#print axioms bulkPhysicalSchwartz_raise

end GinibreWall
