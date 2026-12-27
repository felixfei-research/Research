import FrohlichActualDifferenceIdentity

noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def actualDirectionDerivative (u:(κ→PhysSpace)→E)(A:κ→PhysSpace)(X:κ→PhysSpace):E:=
  fderiv ℝ u X A

def actualDirectionEnergy (u:(κ→PhysSpace)→E)(A:κ→PhysSpace):ℝ:=
  ∫ X,‖actualDirectionDerivative u A X‖^2 ∂particleVolume κ

theorem actual_direction_derivative_continuous (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(A:κ→PhysSpace):
    Continuous (actualDirectionDerivative u A):=(hu.continuous_fderiv le_rfl).clm_apply continuous_const

theorem actual_direction_derivative_compact (u:(κ→PhysSpace)→E)(hc:HasCompactSupport u)(A:κ→PhysSpace):
    HasCompactSupport (actualDirectionDerivative u A):=hc.fderiv_apply ℝ A

theorem actual_direction_sq_integrable (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)(A:κ→PhysSpace):
    Integrable (fun X=>‖actualDirectionDerivative u A X‖^2) (particleVolume κ):=
  ((actual_direction_derivative_continuous u hu A).norm.pow 2).integrable_of_hasCompactSupport
    ((actual_direction_derivative_compact u hc A).norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))

theorem actual_direction_energy_nonneg (u:(κ→PhysSpace)→E)(A:κ→PhysSpace):
    0≤actualDirectionEnergy u A:=integral_nonneg (fun _=>sq_nonneg _)

/-- Fundamental theorem on a physical translation segment, with the
actual squared directional derivative rather than a Fourier premise. -/
theorem actual_first_diff_pointwise_sq (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)
    (A:κ→PhysSpace)(t:ℝ)(X:κ→PhysSpace):
    ‖actualFirstDiff u A t X‖^2≤t^2*(∫ s in (0:ℝ)..1,‖actualDirectionDerivative u A (X+(s*t)•A)‖^2):=by
  let f:=fun s:ℝ=>u (X+s•(t•A))
  let d:=fun s:ℝ=>t•actualDirectionDerivative u A (X+(s*t)•A)
  have hderiv(s:ℝ):HasDerivAt f (d s) s:=by
    have hline:HasDerivAt (fun b:ℝ=>X+b•(t•A)) (t•A) s:=by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id s).smul_const (t•A)).const_add X)
    have H:=((hu.differentiable (by norm_num) (X+s•(t•A))).hasFDerivAt).comp_hasDerivAt s hline
    simpa only [d,f,actualDirectionDerivative,smul_smul,map_smul] using H
  have hd:Continuous d:=continuous_const.smul ((actual_direction_derivative_continuous u hu A).comp
    (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
  have hi:IntervalIntegrable d volume 0 1:=hd.intervalIntegrable _ _
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hderiv s) hi
  have he: (∫ s in (0:ℝ)..1,d s)=actualFirstDiff u A t X:=by
    rw [H]
    simp [f,actualFirstDiff]
  let μ:Measure ℝ:=volume.restrict (Ioc 0 1)
  haveI : IsFiniteMeasure μ:=⟨by simp [μ,Measure.restrict_apply,Real.volume_Ioc]⟩
  have hN:(∫ s:ℝ,(1:ℝ) ∂μ)=1:=by
    rw [integral_const,smul_eq_mul, measureReal_restrict_apply_univ]
    simp [μ,measureReal_def,Real.volume_Ioc]
  have hdI:Integrable d μ:=by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).1 hi
  have hd2:Integrable (fun s=>‖d s‖^2) μ:=by
    have H:= (hd.norm.pow 2).intervalIntegrable (μ:=volume) (0:ℝ) 1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).1 H
  have A0:=actual_weighted_mean_sq (μ:=μ) (fun _=> (1:ℝ)) d (integrable_const _) (fun _=>zero_le_one) hN
    (by simpa only [one_smul] using hdI) (by simpa only [one_mul] using hd2)
  simp only [one_smul,one_mul] at A0
  change ‖∫ s in Ioc (0:ℝ) 1,d s‖^2≤∫ s in Ioc (0:ℝ) 1,‖d s‖^2 at A0
  rw [←intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),
    ←intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),he] at A0
  simp_rw [d,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,intervalIntegral.integral_const_mul] at A0
  exact A0

theorem actual_first_diff_energy_bound (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)
    (A:κ→PhysSpace)(t:ℝ):
    actualFirstDiffMass u A t≤t^2*actualDirectionEnergy u A:=by
  let μ:=particleVolume κ
  let ν:Measure ℝ:=volume.restrict (Ioc 0 1)
  haveI:μ.IsAddRightInvariant:=by unfold μ;rw [particleVolume_eq_volume];infer_instance
  have hν:ν univ=1:=by simp [ν,Measure.restrict_apply,Real.volume_Ioc]
  let F:=fun X:κ→PhysSpace=>fun s:ℝ=>ENNReal.ofReal (t^2*‖actualDirectionDerivative u A (X+(s*t)•A)‖^2)
  have hF:Measurable (Function.uncurry F):=by
    have hC:Continuous (fun p:(κ→PhysSpace)×ℝ=>actualDirectionDerivative u A
        (p.1+(p.2*t)•A)):=(actual_direction_derivative_continuous u hu A).comp
          (continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const))
    exact (continuous_const.mul (hC.norm.pow 2)).measurable.ennreal_ofReal
  have hderiv:=actual_direction_sq_integrable u hu hc A
  have hD:=first_diff_sq_integrable u hu.continuous hc A t
  have hBound(X:κ→PhysSpace):ENNReal.ofReal (‖actualFirstDiff u A t X‖^2)≤∫⁻ s,F X s ∂ν:=by
    have H:=actual_first_diff_pointwise_sq u hu A t X
    rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)] at H
    apply (ENNReal.ofReal_le_ofReal H).trans
    have hcont:Continuous (fun s:ℝ=>t^2*‖actualDirectionDerivative u A (X+(s*t)•A)‖^2):=
      continuous_const.mul (((actual_direction_derivative_continuous u hu A).comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).norm.pow 2)
    have hI:Integrable (fun s=>t^2*‖actualDirectionDerivative u A (X+(s*t)•A)‖^2) ν:=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:(0:ℝ)≤1)).1 (hcont.intervalIntegrable _ _)
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))),integral_const_mul]
  have H:ENNReal.ofReal (actualFirstDiffMass u A t)≤∫⁻ X,∫⁻ s,F X s ∂ν ∂μ:=by
    unfold actualFirstDiffMass
    rw [ofReal_integral_eq_lintegral_ofReal hD (Eventually.of_forall (fun _=>sq_nonneg _))]
    exact lintegral_mono hBound
  have hs(s:ℝ):(∫⁻ X,F X s ∂μ)=ENNReal.ofReal (t^2*actualDirectionEnergy u A):=by
    have hI:Integrable (fun X=>t^2*‖actualDirectionDerivative u A (X+(s*t)•A)‖^2) μ:=
      (hderiv.comp_add_right ((s*t)•A)).const_mul _
    unfold F
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))),
      integral_const_mul]
    have Hshift:=integral_add_right_eq_self (μ:=μ)
      (fun X=>‖actualDirectionDerivative u A X‖^2) ((s*t)•A)
    rw [Hshift]
    rfl
  rw [lintegral_lintegral_swap hF.aemeasurable] at H
  simp_rw [hs,lintegral_const,hν,mul_one] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (actual_direction_energy_nonneg u A))).mp H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_first_diff_pointwise_sq
#print axioms NeutralFrohlichFock.actual_first_diff_energy_bound
