import BOActualHardyDiagonal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Actual positive scalar spectral measures: bounded second moment
gives a uniform fixed compact mass bound; the imaginary part of a
nonreal Cauchy transform cannot vanish in any such weak limit. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ENNReal
namespace BOActual

def actualMomentCore (L:ℝ):Set ℝ:={s|s^2≤L^2}

theorem actual_moment_core_measurable (L:ℝ):MeasurableSet (actualMomentCore L):=
  measurableSet_le (measurable_id.pow_const 2) measurable_const

theorem actual_spectral_core_mass (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (C L:ℝ) (hL:0<L) (hC:0≤C) (hL2:2*C≤L^2)
    (hI:Integrable (fun s:ℝ=>s^2) μ) (hMoment:(∫ s:ℝ,s^2 ∂μ)≤C):
    (1:ℝ)/2≤μ.real (actualMomentCore L) := by
  let K:=actualMomentCore L
  have hK:MeasurableSet K:=actual_moment_core_measurable L
  have hInd:Integrable (Kᶜ.indicator (fun _=>L^2)) μ:=(integrable_const _).indicator hK.compl
  have hBound (s:ℝ):Kᶜ.indicator (fun _=>L^2) s≤s^2:=by
    by_cases hs:s∈K
    · rw [indicator_of_notMem (by simpa using hs)]
      positivity
    · rw [indicator_of_mem (by simpa using hs)]
      exact le_of_lt (lt_of_not_ge hs)
  have h:=integral_mono hInd hI hBound
  rw [integral_indicator_const _ hK.compl,smul_eq_mul] at h
  have hTotal:μ.real K+μ.real Kᶜ=1:=by
    rw [measureReal_add_measureReal_compl hK,measureReal_univ_eq_one]
  have ht:μ.real Kᶜ≤1/2:=by
    by_contra hn
    have ht':1/2<μ.real Kᶜ:=lt_of_not_ge hn
    have h':L^2/2<μ.real Kᶜ*L^2:=by
      simpa only [div_eq_mul_inv,mul_comm (L^2),one_mul] using (mul_lt_mul_of_pos_right ht' (sq_pos_of_pos hL))
    linarith only [h',h,hMoment,hL2]
  linarith only [ht,hTotal]

def actualCauchyImagKernel (u v s:ℝ):ℝ:=v/((s-u)^2+v^2)

theorem actual_Cauchy_imag_kernel_bounds (u v:ℝ) (hv:0<v) (s:ℝ):
    0≤actualCauchyImagKernel u v s ∧ actualCauchyImagKernel u v s≤1/v := by
  have hp:0<(s-u)^2+v^2:=by positivity
  constructor
  · exact div_nonneg hv.le hp.le
  · unfold actualCauchyImagKernel
    apply (div_le_div_iff₀ hp hv).mpr
    nlinarith [sq_nonneg (s-u)]

theorem actual_Cauchy_imag_kernel_integrable (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (u v:ℝ) (hv:0<v):Integrable (actualCauchyImagKernel u v) μ := by
  apply Integrable.of_bound ((measurable_const.div (((measurable_id.sub measurable_const).pow_const 2).add measurable_const)).aestronglyMeasurable) (1/v)
  exact ae_of_all _ fun s=>by
    change ‖actualCauchyImagKernel u v s‖≤1/v
    rw [Real.norm_of_nonneg (actual_Cauchy_imag_kernel_bounds u v hv s).1]
    exact (actual_Cauchy_imag_kernel_bounds u v hv s).2

theorem actual_Cauchy_imag_uniform_lower (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (u v L C:ℝ) (hv:0<v) (hL:0<L) (hC:0≤C) (hL2:2*C≤L^2)
    (hI:Integrable (fun s:ℝ=>s^2) μ) (hMoment:(∫ s:ℝ,s^2 ∂μ)≤C):
    0<v/(2*((L+|u|)^2+v^2)) ∧
      v/(2*((L+|u|)^2+v^2))≤∫ s,actualCauchyImagKernel u v s ∂μ := by
  let K:=actualMomentCore L
  let q:=v/((L+|u|)^2+v^2)
  have hK:MeasurableSet K:=actual_moment_core_measurable L
  have hq:0<q:=by unfold q;positivity
  have hInd:Integrable (K.indicator (fun _=>q)) μ:=(integrable_const _).indicator hK
  have hBound (s:ℝ):K.indicator (fun _=>q) s≤actualCauchyImagKernel u v s:=by
    by_cases hs:s∈K
    · rw [indicator_of_mem hs]
      have hS:s^2≤L^2:=hs
      have hS':|s|≤L:=by nlinarith [sq_abs s,abs_nonneg s]
      have hAbs:|s-u|≤L+|u|:=by
        exact (abs_sub _ _).trans (add_le_add_right hS' _)
      have hSq:(s-u)^2≤(L+|u|)^2:=by nlinarith [sq_abs (s-u),abs_nonneg (s-u)]
      unfold q actualCauchyImagKernel
      apply div_le_div_of_nonneg_left hv.le (by positivity)
      linarith only [hSq]
    · rw [indicator_of_notMem hs]
      exact (actual_Cauchy_imag_kernel_bounds u v hv s).1
  have h:=integral_mono hInd (actual_Cauchy_imag_kernel_integrable μ u v hv) hBound
  rw [integral_indicator_const _ hK,smul_eq_mul] at h
  have hMass:=actual_spectral_core_mass μ C L hL hC hL2 hI hMoment
  have hLower:q/2≤μ.real K*q:=by nlinarith only [mul_le_mul_of_nonneg_right hMass hq.le]
  have he:q/2=v/(2*((L+|u|)^2+v^2)):=by unfold q;field_simp
  exact ⟨he ▸ (by positivity : 0<q/2),he ▸ hLower.trans h⟩

#print axioms BOActual.actual_moment_core_measurable
#print axioms BOActual.actual_spectral_core_mass
#print axioms BOActual.actual_Cauchy_imag_kernel_bounds
#print axioms BOActual.actual_Cauchy_imag_kernel_integrable
#print axioms BOActual.actual_Cauchy_imag_uniform_lower
end BOActual
