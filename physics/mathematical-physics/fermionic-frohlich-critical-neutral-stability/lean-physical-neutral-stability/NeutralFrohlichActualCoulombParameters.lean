import NeutralFrohlichActualRegularizedCoulombIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact Feynman parameter and beta integral for the actual
Coulomb convolution. Endpoint singularities of beta are treated
by the nonnegative derivative integrability theorem. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace NeutralFrohlichGram

def feynmanMix (A B t : ℝ) : ℝ := (1-t)*A+t*B

theorem feynman_mix_pos {A B : ℝ} (hA:0<A) (hB:0<B) {t : ℝ} (ht:t∈Icc (0:ℝ) 1) :
    0<feynmanMix A B t := by
  unfold feynmanMix
  by_cases ht0:t=0
  · simp [ht0,hA]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hA.le)
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hB)

theorem actual_feynman_parameter_integral {A B : ℝ} (hA:0<A) (hB:0<B) :
    (∫ t : ℝ in Ioo 0 1,(feynmanMix A B t)⁻¹^2)=A⁻¹*B⁻¹ := by
  by_cases hAB:A=B
  · subst B
    have he : ∀ t : ℝ,feynmanMix A A t=A := fun t=>by unfold feynmanMix;ring
    simp_rw [he]
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_const]
    simp [pow_two]
  let G (t : ℝ) := -(B-A)⁻¹*(feynmanMix A B t)⁻¹
  have hD (t : ℝ) (ht:t∈Icc (0:ℝ) 1) : HasDerivAt G ((feynmanMix A B t)⁻¹^2) t := by
    have h0 : 0<feynmanMix A B t := feynman_mix_pos hA hB ht
    have hM : HasDerivAt (fun t=>feynmanMix A B t) (B-A) t := by
      unfold feynmanMix
      convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const A).add
        ((hasDerivAt_id t).mul_const B) using 1 <;> simp <;> ring
    have h := (hM.inv h0.ne').const_mul (-(B-A)⁻¹)
    convert h using 1
    field_simp [sub_ne_zero.mpr (Ne.symm hAB),h0.ne']
  have hc : ContinuousOn G (Icc (0:ℝ) 1) := by
    unfold G
    exact continuousOn_const.mul ((show Continuous (fun t=>feynmanMix A B t) by unfold feynmanMix;fun_prop).continuousOn.inv₀
      (fun t ht=>(feynman_mix_pos hA hB ht).ne'))
  have hI := intervalIntegral.intervalIntegrable_deriv_of_nonneg (a:=(0:ℝ)) (b:=1)
    (by simpa [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hc)
    (fun t ht=>hD t (by
      have hh : t∈Ioo (0:ℝ) 1 := by simpa using ht
      exact Ioo_subset_Icc_self hh))
    (fun t _=>sq_nonneg ((feynmanMix A B t)⁻¹))
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc (fun t ht=>hD t (Ioo_subset_Icc_self ht)) hI]
  unfold G feynmanMix
  simp
  field_simp [sub_ne_zero.mpr (Ne.symm hAB),hA.ne',hB.ne']
  ring

theorem actual_feynman_parameter_lintegral {A B : ℝ} (hA:0<A) (hB:0<B) :
    (∫⁻ t in Ioo (0:ℝ) 1,ENNReal.ofReal ((feynmanMix A B t)⁻¹^2))=ENNReal.ofReal (A⁻¹*B⁻¹) := by
  have h := actual_feynman_parameter_integral hA hB
  have hI : IntegrableOn (fun t=>(feynmanMix A B t)⁻¹^2) (Ioo (0:ℝ) 1) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (ne_of_gt (by positivity : 0<A⁻¹*B⁻¹)) h.symm
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>sq_nonneg _),h]

theorem actual_arcsin_derivative_interior (x : ℝ) (h1:-1<x) (h2:x<1) :
    HasDerivAt Real.arcsin (1/Real.sqrt (1-x^2)) x := by
  have hPos : 0<1-x^2 := by nlinarith [mul_pos (show 0<1-x by linarith) (show 0<1+x by linarith)]
  let s := Real.sqrt (1-x^2)
  have hs : 0<s := Real.sqrt_pos.2 hPos
  have hSsq : s^2=1-x^2 := Real.sq_sqrt hPos.le
  have hA : HasDerivAt (fun z:ℝ=>1-z^2) (-2*x) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2) using 1 <;> norm_num <;> ring
  have hB := hA.sqrt hPos.ne'
  have hQ := (hasDerivAt_id x).div hB hs.ne'
  have h := (Real.hasDerivAt_arctan _).comp x hQ
  have he : (fun z : ℝ=>Real.arctan (z/Real.sqrt (1-z^2))) =ᶠ[𝓝 x] Real.arcsin :=
    by
      filter_upwards [show ∀ᶠ z in 𝓝 x,z∈Ioo (-1:ℝ) 1 from Ioo_mem_nhds h1 h2] with z hz
      exact (Real.arcsin_eq_arctan hz).symm
  have hh : HasDerivAt (fun z : ℝ=>Real.arctan (z/Real.sqrt (1-z^2)))
      ((1/(1+(x/s)^2))*((1*s-x*(-2*x/(2*s)))/s^2)) x := h
  have hden : 0<1+(x/s)^2 := by positivity
  have heq : (1/(1+(x/s)^2))*((1*s-x*(-2*x/(2*s)))/s^2)=1/s := by
    field_simp [hs.ne',hden.ne']
    nlinarith only [hSsq]
  rw [heq] at hh
  exact hh.congr_of_eventuallyEq he.symm

theorem actual_beta_half_integral :
    (∫ t : ℝ in Ioo 0 1,(Real.sqrt (t*(1-t)))⁻¹)=Real.pi := by
  let F (t : ℝ) := Real.arcsin (2*t-1)
  let D (t : ℝ) := (Real.sqrt (t*(1-t)))⁻¹
  have hc : ContinuousOn F (Icc (0:ℝ) 1) :=
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn
  have hD (t : ℝ) (ht:t∈Ioo (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have h1 : -1<2*t-1 := by linarith [ht.1]
    have h2 : 2*t-1<1 := by linarith [ht.2]
    have hLin : HasDerivAt (fun z : ℝ=>2*z-1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h := (actual_arcsin_derivative_interior (2*t-1) h1 h2).comp t hLin
    convert h using 1
    unfold D
    rw [show 1-(2*t-1)^2=4*(t*(1-t)) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num [Real.sqrt_sq]
    ring
  have hI := intervalIntegral.intervalIntegrable_deriv_of_nonneg (a:=(0:ℝ)) (b:=1)
    (by simpa [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hc)
    (fun t ht=>hD t (by simpa using ht)) (fun t _=>inv_nonneg.mpr (Real.sqrt_nonneg _))
  change (∫ t in Ioo (0:ℝ) 1,D t)=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc hD hI]
  unfold F
  norm_num [Real.arcsin_one,Real.arcsin_neg_one]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.feynman_mix_pos
#print axioms NeutralFrohlichGram.actual_feynman_parameter_integral
#print axioms NeutralFrohlichGram.actual_feynman_parameter_lintegral
#print axioms NeutralFrohlichGram.actual_arcsin_derivative_interior
#print axioms NeutralFrohlichGram.actual_beta_half_integral
