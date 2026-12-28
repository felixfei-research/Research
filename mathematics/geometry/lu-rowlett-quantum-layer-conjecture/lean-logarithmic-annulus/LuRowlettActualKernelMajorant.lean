import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Set Real MeasureTheory ENNReal Filter
noncomputable section
namespace LuRowlettLogPotential

def annulus : Set ℂ := {w|1<‖w‖ ∧ ‖w‖<2}
def etaBall : Set ℂ := Metric.closedBall 0 4
def nearKernel (w η:ℂ) :ℝ := Real.log ‖w-η‖-Real.log (max 1 ‖η‖)
def radialMajorant (z:ℂ) :ℝ := 6+‖z‖⁻¹
def majorantIntegral := ∫⁻ z:ℂ,(Metric.closedBall 0 6).indicator (fun z=>ENNReal.ofReal (radialMajorant z)) z

theorem annulusMeasurable : MeasurableSet annulus := by
  exact ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet

theorem radialMajorantMeasurable : Measurable radialMajorant := by
  unfold radialMajorant; fun_prop

theorem radialMajorantNonneg (z:ℂ) : 0≤radialMajorant z := by unfold radialMajorant; positivity

theorem majorantIntegralFinite : majorantIntegral<⊤ := by
  unfold majorantIntegral
  rw [←Complex.lintegral_comp_polarCoord_symm]
  let U:Set (ℝ×ℝ):=Ioc 0 6 ×ˢ Ioo (-Real.pi) Real.pi
  let F:=fun p:ℝ×ℝ=>U.indicator (fun _=>ENNReal.ofReal 37) p
  have hmono : (∫⁻ p in polarCoord.target,ENNReal.ofReal p.1 •
      (Metric.closedBall (0:ℂ) 6).indicator (fun z=>ENNReal.ofReal (radialMajorant z)) (Complex.polarCoord.symm p))≤∫⁻ p in polarCoord.target,F p := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    have hr:0<p.1:=hp.1
    by_cases h:p.1≤6
    · have hb:Complex.polarCoord.symm p∈Metric.closedBall (0:ℂ) 6:=by
        rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hr]
        exact h
      have hU:p∈U:=⟨⟨hr,h⟩,hp.2⟩
      rw [indicator_of_mem hb,show F p=ENNReal.ofReal 37 by simp [F,hU]]
      unfold radialMajorant
      rw [Complex.norm_polarCoord_symm,abs_of_pos hr,smul_eq_mul,←ENNReal.ofReal_mul hr.le]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_add,mul_inv_cancel₀ hr.ne']
      linarith
    · have hb:Complex.polarCoord.symm p∉Metric.closedBall (0:ℂ) 6:=by
        rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hr]
        exact h
      rw [indicator_of_notMem hb,smul_zero]
      exact bot_le
  have hF : (∫⁻ p:ℝ×ℝ,F p)<⊤ := by
    unfold F
    rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),lintegral_const,Measure.restrict_apply_univ]
    change ENNReal.ofReal 37*((volume:Measure ℝ).prod (volume:Measure ℝ)) U<⊤
    unfold U
    rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact lt_of_le_of_lt (hmono.trans (setLIntegral_le_lintegral _ _)) hF

theorem translatedKernelIntegralBound (η:ℂ) (hη:η∈etaBall) :
    (∫⁻ w in annulus,ENNReal.ofReal (radialMajorant (w-η)))≤majorantIntegral := by
  rw [←lintegral_indicator annulusMeasurable]
  have hmono:∀ w:ℂ,annulus.indicator (fun w=>ENNReal.ofReal (radialMajorant (w-η))) w ≤
      (Metric.closedBall (0:ℂ) 6).indicator (fun z=>ENNReal.ofReal (radialMajorant z)) (w-η) := by
    intro w
    by_cases hw:w∈annulus
    · have hη' : ‖η‖≤4:=by simpa [etaBall,Metric.mem_closedBall,dist_zero_right] using hη
      have h6 : ‖w-η‖≤6:=(norm_sub_le _ _).trans (by linarith only [hw.2,hη'])
      have hb:w-η∈Metric.closedBall (0:ℂ) 6:=by simpa [Metric.mem_closedBall,dist_zero_right] using h6
      simp [hw,hb]
    · simp [hw]
  apply le_trans (lintegral_mono hmono)
  unfold majorantIntegral
  simpa only [sub_eq_add_neg] using le_of_eq (lintegral_add_right_eq_self ((Metric.closedBall (0:ℂ) 6).indicator (fun z=>ENNReal.ofReal (radialMajorant z))) (-η))

#print axioms majorantIntegralFinite
#print axioms translatedKernelIntegralBound
end LuRowlettLogPotential
