import FrohlichActualWeightedMean
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def actualFirstDiff (u:(κ→PhysSpace)→E)(A:κ→PhysSpace)(t:ℝ)(X:κ→PhysSpace):E :=
  u (X+t•A)-u X

def actualSecondDiff (u:(κ→PhysSpace)→E)(A:κ→PhysSpace)(t:ℝ)(X:κ→PhysSpace):E :=
  (u (X+t•A)-u X)-(u X-u (X-t•A))

def actualFirstDiffMass (u:(κ→PhysSpace)→E)(A:κ→PhysSpace)(t:ℝ):ℝ :=
  ∫ X,‖actualFirstDiff u A t X‖^2 ∂particleVolume κ

def actualSecondDiffMass (u:(κ→PhysSpace)→E)(A:κ→PhysSpace)(t:ℝ):ℝ :=
  ∫ X,‖actualSecondDiff u A t X‖^2 ∂particleVolume κ

theorem first_diff_continuous (u:(κ→PhysSpace)→E)(hu:Continuous u)(A:κ→PhysSpace)(t:ℝ):
    Continuous (actualFirstDiff u A t):=
  (hu.comp (continuous_id.add continuous_const)).sub hu

theorem first_diff_compact (u:(κ→PhysSpace)→E)(hc:HasCompactSupport u)(A:κ→PhysSpace)(t:ℝ):
    HasCompactSupport (actualFirstDiff u A t):=
  (hc.comp_homeomorph (Homeomorph.addRight (t•A))).sub hc

theorem second_diff_continuous (u:(κ→PhysSpace)→E)(hu:Continuous u)(A:κ→PhysSpace)(t:ℝ):
    Continuous (actualSecondDiff u A t):=
  (first_diff_continuous u hu A t).sub (hu.sub (hu.comp (continuous_id.sub continuous_const)))

theorem second_diff_compact (u:(κ→PhysSpace)→E)(hc:HasCompactSupport u)(A:κ→PhysSpace)(t:ℝ):
    HasCompactSupport (actualSecondDiff u A t):=by
  have h:HasCompactSupport (fun X=>u (X-t•A)):=by
    simpa only [sub_eq_add_neg] using hc.comp_homeomorph (Homeomorph.addRight (-(t•A)))
  exact (first_diff_compact u hc A t).sub (hc.sub h)

theorem first_diff_sq_integrable (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)
    (A:κ→PhysSpace)(t:ℝ):
    Integrable (fun X=>‖actualFirstDiff u A t X‖^2) (particleVolume κ):=
  ((first_diff_continuous u hu A t).norm.pow 2).integrable_of_hasCompactSupport
    ((first_diff_compact u hc A t).norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))

theorem second_diff_sq_integrable (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)
    (A:κ→PhysSpace)(t:ℝ):
    Integrable (fun X=>‖actualSecondDiff u A t X‖^2) (particleVolume κ):=
  ((second_diff_continuous u hu A t).norm.pow 2).integrable_of_hasCompactSupport
    ((second_diff_compact u hc A t).norm.comp_left (g:=fun x:ℝ=>x^2) (by norm_num))

theorem first_diff_mass_nonneg (u:(κ→PhysSpace)→E)(A:κ→PhysSpace)(t:ℝ):
    0≤actualFirstDiffMass u A t:=integral_nonneg (fun X=>sq_nonneg _)

theorem second_diff_mass_nonneg (u:(κ→PhysSpace)→E)(A:κ→PhysSpace)(t:ℝ):
    0≤actualSecondDiffMass u A t:=integral_nonneg (fun X=>sq_nonneg _)

theorem actual_first_diff_mass_measurable (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(A:κ→PhysSpace):
    Measurable (actualFirstDiffMass u A):=by
  have hC:Continuous (fun p:ℝ×(κ→PhysSpace)=>actualFirstDiff u A p.1 p.2):=
    (hu.comp (continuous_snd.add (continuous_fst.smul continuous_const))).sub (hu.comp continuous_snd)
  have he(t:ℝ):actualFirstDiffMass u A t=
      (∫⁻ X,ENNReal.ofReal (‖actualFirstDiff u A t X‖^2) ∂particleVolume κ).toReal:=by
    rw [←ofReal_integral_eq_lintegral_ofReal (first_diff_sq_integrable u hu hc A t)
      (Eventually.of_forall (fun _=>sq_nonneg _))]
    change actualFirstDiffMass u A t=(ENNReal.ofReal (actualFirstDiffMass u A t)).toReal
    rw [ENNReal.toReal_ofReal (first_diff_mass_nonneg u A t)]
  rw [funext he]
  exact (ENNReal.measurable_toReal.comp ((hC.norm.pow 2).measurable.ennreal_ofReal.lintegral_prod_right'))

theorem actual_second_diff_mass_measurable (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(A:κ→PhysSpace):
    Measurable (actualSecondDiffMass u A):=by
  have hC:Continuous (fun p:ℝ×(κ→PhysSpace)=>actualSecondDiff u A p.1 p.2):=
    ((hu.comp (continuous_snd.add (continuous_fst.smul continuous_const))).sub (hu.comp continuous_snd)).sub
      ((hu.comp continuous_snd).sub (hu.comp (continuous_snd.sub (continuous_fst.smul continuous_const))))
  have he(t:ℝ):actualSecondDiffMass u A t=
      (∫⁻ X,ENNReal.ofReal (‖actualSecondDiff u A t X‖^2) ∂particleVolume κ).toReal:=by
    rw [←ofReal_integral_eq_lintegral_ofReal (second_diff_sq_integrable u hu hc A t)
      (Eventually.of_forall (fun _=>sq_nonneg _))]
    change actualSecondDiffMass u A t=(ENNReal.ofReal (actualSecondDiffMass u A t)).toReal
    rw [ENNReal.toReal_ofReal (second_diff_mass_nonneg u A t)]
  rw [funext he]
  exact (ENNReal.measurable_toReal.comp ((hC.norm.pow 2).measurable.ennreal_ofReal.lintegral_prod_right'))

/-- Exact integrated second-difference identity. Translating both first
differences uses the actual Haar measure of the physical configuration. -/
theorem actual_second_diff_mass_telescoping (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)
    (A:κ→PhysSpace)(t:ℝ):
    actualSecondDiffMass u A t=4*actualFirstDiffMass u A t-actualFirstDiffMass u A (2*t):=by
  let μ:=particleVolume κ
  let F:=fun X=>actualFirstDiff u A t X
  let B:=fun X:κ→PhysSpace=>F (X-t•A)
  let L:=fun X:κ→PhysSpace=>actualFirstDiff u A (2*t) (X-t•A)
  haveI:μ.IsAddRightInvariant:=by unfold μ;rw [particleVolume_eq_volume];infer_instance
  have hB(X:κ→PhysSpace):B X=u X-u (X-t•A):=by simp [B,F,actualFirstDiff,sub_add_cancel]
  have hL(X:κ→PhysSpace):L X=F X+B X:=by
    unfold L F
    rw [hB]
    unfold actualFirstDiff
    have harg:X-t•A+(2*t)•A=X+t•A:=by
      rw [mul_smul,two_smul];abel
    rw [harg]
    abel
  have he(X:κ→PhysSpace):‖actualSecondDiff u A t X‖^2+‖L X‖^2=2*(‖F X‖^2+‖B X‖^2):=by
    have h2:actualSecondDiff u A t X=F X-B X:=by simp only [actualSecondDiff,F,actualFirstDiff,hB]
    rw [hL,h2]
    have H:=parallelogram_law_with_norm ℝ (F X) (B X)
    linarith
  have hF:=first_diff_sq_integrable u hu hc A t
  have hD:=second_diff_sq_integrable u hu hc A t
  have hBi:Integrable (fun X=>‖B X‖^2) μ:=hF.comp_sub_right (t•A)
  have hLi:Integrable (fun X=>‖L X‖^2) μ:=(first_diff_sq_integrable u hu hc A (2*t)).comp_sub_right (t•A)
  have H:(∫ X,‖actualSecondDiff u A t X‖^2+‖L X‖^2 ∂μ)=
      ∫ X,2*(‖F X‖^2+‖B X‖^2) ∂μ:=integral_congr_ae (Eventually.of_forall he)
  rw [integral_add hD hLi,integral_const_mul,integral_add hF hBi] at H
  have hBe:(∫ X,‖B X‖^2 ∂μ)=actualFirstDiffMass u A t:=
    integral_sub_right_eq_self (fun X=>‖F X‖^2) (t•A)
  have hLe:(∫ X,‖L X‖^2 ∂μ)=actualFirstDiffMass u A (2*t):=
    integral_sub_right_eq_self (fun X=>‖actualFirstDiff u A (2*t) X‖^2) (t•A)
  rw [hBe,hLe] at H
  change actualSecondDiffMass u A t+actualFirstDiffMass u A (2*t)=
    2*(actualFirstDiffMass u A t+actualFirstDiffMass u A t) at H
  linarith

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_first_diff_mass_measurable
#print axioms NeutralFrohlichFock.actual_second_diff_mass_measurable
#print axioms NeutralFrohlichFock.actual_second_diff_mass_telescoping
