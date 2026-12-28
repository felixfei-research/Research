import LuRowlettActualSignedDualTransfer
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem linePoincarePoint (g d:ℝ→ℝ) (hg:∀ x,HasDerivAt g (d x) x)
    (hd:MemLp d 2 volume) (h0:g (-2)=0) (x:ℝ) (hx:x∈Icc (-2) 2) :
    g x^2≤4*(∫ t,d t^2) := by
  let m:Measure ℝ:=volume.restrict (Ioc (-2) x)
  letI:IsFiniteMeasure m:=⟨by
    simp [m,Measure.restrict_apply MeasurableSet.univ,Real.volume_Ioc]⟩
  have hdM:MemLp d 2 m:=hd.restrict _
  have hI:Integrable d m:=hdM.integrable (by norm_num)
  have hSq:=realL2SquareIntegrable d hd
  have hSquareBound:Real.sqrt (∫ t,d t^2 ∂m)≤Real.sqrt (∫ t,d t^2):=
    Real.sqrt_le_sqrt (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun _=>sq_nonneg _)) hSq)
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) (f':=d) (a:=-2) (b:=x)
      (fun y _=>hg y) (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]; exact hI)
  rw [h0,sub_zero,intervalIntegral.integral_of_le hx.1] at hFTC
  have hMmass:(∫ t,(1:ℝ)^2 ∂m)≤4:=by
    rw [one_pow,integral_const,smul_eq_mul,mul_one,Measure.real]
    simp only [m,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (show 0≤x-(-2) by linarith [hx.1])]
    linarith [hx.2]
  have hC:=cauchyIntegralProducts (m:=m) (fun _=>1) d (memLp_const 1) hdM
  simp only [one_mul] at hC
  have hAb:|g x|≤2*Real.sqrt (∫ t,d t^2):=by
    rw [←hFTC]
    apply abs_integral_le_integral_abs.trans
    apply hC.trans
    apply mul_le_mul
    · have h:=Real.sqrt_le_sqrt hMmass; rw [show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at h; exact h
    · exact hSquareBound
    · exact Real.sqrt_nonneg _
    · norm_num
  have h2:=mul_le_mul hAb hAb (abs_nonneg _) (by positivity)
  rw [←sq,←sq,sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))] at h2
  norm_num at h2
  exact h2

theorem testZeroBeyondX (T:AnnularSmoothTest) (x y:ℝ) (hx:2≤|x|) : T.φ (x,y)=0 := by
  let w:=Complex.measurableEquivRealProd.symm (x,y)
  have hnot:w∉annulus:=by
    intro hw
    have h:=Complex.abs_re_le_norm w
    change |x|≤‖w‖ at h
    linarith [hw.2]
  have h:= (T.support w hnot).1
  simpa [onComplex,w] using h

theorem actualAnnularTestPoincare (T:AnnularSmoothTest) :
    (∫ w in annulus,(onComplex T.φ w)^2)≤16*(∫ w in annulus,(onComplex T.dx w)^2) := by
  have hφ:=realL2SquareIntegrable T.φ T.φL2
  have hdx:=realL2SquareIntegrable T.dx T.dxL2
  let A:=fun y:ℝ=>∫ x,(T.dx (x,y))^2
  have hA:Integrable A volume:=hdx.integral_prod_right
  have hB:∀ᵐ y∂(volume:Measure ℝ),∀ x:ℝ,T.φ (x,y)^2≤4*(Set.Icc (-2:ℝ) 2).indicator (fun _=>A y) x:=by
    filter_upwards [hdx.prod_left_ae,T.dxL2.aestronglyMeasurable.prodMk_right] with y hy hyM
    have hyLp:MemLp (fun x=>T.dx (x,y)) 2 volume:=by
      apply (integrable_norm_rpow_iff hyM (by norm_num) (by norm_num)).1
      simpa [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hy
    intro x
    by_cases hx:x∈Icc (-2:ℝ) 2
    · rw [Set.indicator_of_mem hx]
      exact linePoincarePoint (fun t=>T.φ (t,y)) (fun t=>T.dx (t,y)) (fun t=>T.derivX t y)
        hyLp (testZeroBeyondX T (-2) y (by norm_num)) x hx
    · rw [Set.indicator_of_notMem hx,mul_zero]
      have h:2≤|x|:=by
        by_contra! h
        have hh:=abs_lt.mp h
        exact hx ⟨hh.1.le,hh.2.le⟩
      rw [testZeroBeyondX T x y h]; norm_num
  have hBound:(∫ p,T.φ p^2 ∂planarMeasure)≤16*(∫ p,T.dx p^2 ∂planarMeasure):=by
    rw [integral_prod_symm _ hφ,integral_prod_symm _ hdx]
    have hpoint:∀ᵐ y∂(volume:Measure ℝ),(∫ x,T.φ (x,y)^2)≤16*A y:=by
      filter_upwards [hB,hφ.prod_left_ae] with y hy hiy
      have hI:Integrable (fun x=>4*(Set.Icc (-2:ℝ) 2).indicator (fun _=>A y) x) volume:=by
        exact ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (μ:=volume) (s:=Icc (-2:ℝ) 2) (C:=A y) (by simp [Real.volume_Icc]))).const_mul 4
      calc
        _≤∫ x,4*(Set.Icc (-2:ℝ) 2).indicator (fun _=>A y) x:=integral_mono hiy hI hy
        _=16*A y:=by
          rw [integral_const_mul,integral_indicator measurableSet_Icc,integral_const,smul_eq_mul,Measure.real,
            Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
          norm_num; ring
    change (∫ y,∫ x,T.φ (x,y)^2)≤16*∫ y,A y
    rw [←integral_const_mul]
    exact integral_mono_ae hφ.integral_prod_right (hA.const_mul 16) hpoint
  rw [planarToAnnularIntegral T.φ 2 (by norm_num) (fun w hw=>(T.support w hw).1),
    planarToAnnularIntegral T.dx 2 (by norm_num) (fun w hw=>(T.support w hw).2.1)]
  exact hBound

#print axioms linePoincarePoint
#print axioms actualAnnularTestPoincare
end
end LuRowlettLogPotential
