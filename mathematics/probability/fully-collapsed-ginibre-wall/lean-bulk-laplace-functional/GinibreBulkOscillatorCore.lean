import GinibreBulkHermiteSchwartz
import Mathlib.Analysis.Complex.RealDeriv

open MeasureTheory Polynomial ContinuousLinearMap
open scoped Real SchwartzMap ComplexConjugate BigOperators InnerProductSpace ContDiff

namespace GinibreWall

noncomputable def bulkWeightX : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    Complex.ofRealCLM.hasTemperateGrowth

@[simp] lemma bulkWeightX_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bulkWeightX f x = f x * (x : ℂ) := rfl

noncomputable def bulkD := SchwartzMap.derivCLM ℂ (F := ℂ)

noncomputable def bulkOscillatorSchwartz (N y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  -bulkD (bulkD f) + (y₀^2 : ℝ) • f +
    ((2*y₀/N : ℝ) • bulkWeightX f) + (N⁻¹^2 : ℝ) • bulkWeightX (bulkWeightX f)

@[simp] lemma bulkD_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : bulkD f x = deriv f x := rfl

theorem bulkOscillatorSchwartz_apply (N y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bulkOscillatorSchwartz N y₀ f x =
      -(deriv (deriv f) x) + ((bulkChart N y₀ x)^2 : ℝ) • f x := by
  unfold bulkOscillatorSchwartz
  simp only [SchwartzMap.add_apply, SchwartzMap.neg_apply, SchwartzMap.smul_apply,
    bulkD_apply, bulkWeightX_apply, show deriv (⇑(bulkD f)) = deriv (deriv f) from rfl,
    Complex.real_smul]
  unfold bulkChart
  push_cast
  ring

lemma bulkRawMode_smooth (N y₀ : ℝ) (k : ℕ) : ContDiff ℝ ∞ (bulkRawMode N y₀ k) := by
  unfold bulkRawMode bulkChartGaussian bulkChart
  simp_rw [eval_eq_sum_range]
  fun_prop

theorem bulkPhysicalSchwartz_eigen (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) :
    bulkOscillatorSchwartz N y₀ (bulkPhysicalSchwartz N hN y₀ k) =
      ((2*(k:ℝ)+1)/N) • bulkPhysicalSchwartz N hN y₀ k := by
  let c := (Real.sqrt N)⁻¹ * ((sN N)⁻¹^k / Real.sqrt (wallNorm N k))
  have he (v : ℝ) : bulkPhysicalSchwartz N hN y₀ k v = ((c * bulkRawMode N y₀ k v : ℝ) : ℂ) := by
    rw [bulkPhysicalSchwartz_apply, bulkPhysicalValue_normalization N hN]
    unfold bulkHermiteValue pN bulkRawMode bulkChartGaussian bulkGaussian c
    push_cast
    ring
  have hEq : (⇑(bulkPhysicalSchwartz N hN y₀ k)) = fun v => ((c * bulkRawMode N y₀ k v : ℝ) : ℂ) :=
    funext he
  have hd : deriv (fun v => ((c * bulkRawMode N y₀ k v : ℝ) : ℂ)) =
      fun v => ((c * deriv (bulkRawMode N y₀ k) v : ℝ) : ℂ) := by
    funext v
    exact ((((bulkRawMode_smooth N y₀ k).differentiable (by simp) v).hasDerivAt.const_mul c).ofReal_comp).deriv
  have hdd : deriv (fun v => ((c * deriv (bulkRawMode N y₀ k) v : ℝ) : ℂ)) =
      fun v => ((c * deriv (deriv (bulkRawMode N y₀ k)) v : ℝ) : ℂ) := by
    funext v
    have hcs := (contDiff_infty_iff_deriv.mp (bulkRawMode_smooth N y₀ k)).2.differentiable (by simp)
    exact ((hcs v).hasDerivAt.const_mul c).ofReal_comp.deriv
  ext v
  rw [bulkOscillatorSchwartz_apply, SchwartzMap.smul_apply, hEq, hd, hdd]
  simp only [Complex.real_smul]
  have hh := congrArg Complex.ofReal (bulk_actual_mode_eigen_equation hN y₀ v k)
  push_cast at hh ⊢
  linear_combination (c : ℂ) * hh

lemma bulkSchwartz_mul_integrable (f g : 𝓢(ℝ, ℂ)) : Integrable (fun x => f x * g x) :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) g.hasTemperateGrowth f).integrable

theorem bulkOscillator_integration_by_parts (N y₀ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, f x * bulkOscillatorSchwartz N y₀ g x) =
      ∫ x : ℝ, bulkOscillatorSchwartz N y₀ f x * g x := by
  let V : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ) := fun f => (y₀^2 : ℝ) • f +
    ((2*y₀/N : ℝ) • bulkWeightX f) + (N⁻¹^2 : ℝ) • bulkWeightX (bulkWeightX f)
  have he (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
      V f x = (bulkChart N y₀ x)^2 • f x := by
    unfold V bulkChart
    simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, bulkWeightX_apply, Complex.real_smul]
    push_cast
    ring
  have ho (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
      bulkOscillatorSchwartz N y₀ f x = -(bulkD (bulkD f)) x + V f x := by
    unfold bulkOscillatorSchwartz V
    simp [add_assoc]
  simp_rw [ho, mul_add, add_mul, mul_neg, neg_mul]
  have hi1 : (∫ x : ℝ, -(f x * (bulkD (bulkD g)) x) + f x * (V g) x) =
      -(∫ x : ℝ, f x * (bulkD (bulkD g)) x) + ∫ x : ℝ, f x * (V g) x := by
    have h := integral_add ((bulkSchwartz_mul_integrable f (bulkD (bulkD g))).neg)
      (bulkSchwartz_mul_integrable f (V g))
    simpa only [Pi.neg_apply, integral_neg] using h
  have hi2 : (∫ x : ℝ, -((bulkD (bulkD f)) x * g x) + (V f) x * g x) =
      -(∫ x : ℝ, (bulkD (bulkD f)) x * g x) + ∫ x : ℝ, (V f) x * g x := by
    have h := integral_add ((bulkSchwartz_mul_integrable (bulkD (bulkD f)) g).neg)
      (bulkSchwartz_mul_integrable (V f) g)
    simpa only [Pi.neg_apply, integral_neg] using h
  rw [hi1, hi2]
  congr 1
  · have h1 := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f (bulkD g)
    have h2 := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (bulkD f) g
    change (∫ x : ℝ, f x * bulkD (bulkD g) x) = -(∫ x : ℝ, bulkD f x * bulkD g x) at h1
    change (∫ x : ℝ, bulkD f x * bulkD g x) = -(∫ x : ℝ, bulkD (bulkD f) x * g x) at h2
    rw [h1,h2,neg_neg]
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [he, he]
    simp only [Complex.real_smul]
    ring

theorem bulkOscillator_actual_coeff (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp (bulkOscillatorSchwartz N y₀ f)) k =
      ((2*(k:ℝ)+1)/N : ℝ) * (bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp f) k := by
  let e := bulkPhysicalSchwartz N hN y₀ k
  have hre (x : ℝ) : conj (e x) = e x := by
    simp [e, bulkPhysicalSchwartz, bulkSchwartzCastReal_apply]
  have h (g : 𝓢(ℝ, ℂ)) :
      ⟪bulkPhysicalBasis N hN y₀ k, bulkSchwartzLp g⟫_ℂ = ∫ x : ℝ, e x * g x := by
    rw [bulkPhysicalBasis_toLp, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp e 2 volume, SchwartzMap.coeFn_toLp g 2 volume] with x hx hy
    change bulkSchwartzLp e x = _ at hx
    change bulkSchwartzLp g x = _ at hy
    change ⟪bulkSchwartzLp e x, bulkSchwartzLp g x⟫_ℂ = _
    rw [hx,hy]
    simp [RCLike.inner_apply, hre, mul_comm]
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h, h,
    bulkOscillator_integration_by_parts]
  change (∫ x : ℝ, bulkOscillatorSchwartz N y₀ (bulkPhysicalSchwartz N hN y₀ k) x * f x) = _
  rw [bulkPhysicalSchwartz_eigen]
  simp_rw [SchwartzMap.smul_apply, Complex.real_smul, mul_assoc, integral_const_mul]
  rfl

#print axioms bulkPhysicalSchwartz_eigen
#print axioms bulkOscillator_actual_coeff

end GinibreWall
