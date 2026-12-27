import FrohlichActualHighFrequency
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def ltSecondD (u:(κ→PhysSpace)→E)(i:κ)(r:ℝ)(z:PhysSpace)(X:κ→PhysSpace):ℝ≥0∞:=
  ENNReal.ofReal (‖actualSecondDiff u (particleProbeInsertion i z) r X‖^2)
def ltScaleWeight (r:ℝ):ℝ≥0∞:=ENNReal.ofReal ((r⁻¹)^3)
def ltKernelWeight (z:PhysSpace):ℝ≥0∞:=ENNReal.ofReal ((1/4)*actualLTKernel z)

theorem lt_scale_weight_meas:Measurable ltScaleWeight:=(measurable_id.inv.pow_const 3).ennreal_ofReal
theorem lt_kernel_weight_meas:Measurable ltKernelWeight:=(continuous_const.mul actual_lt_kernel_cont).measurable.ennreal_ofReal

theorem lt_secondD_meas (u:(κ→PhysSpace)→E)(hu:Continuous u)(i:κ):
    Measurable (fun p:ℝ×PhysSpace×(κ→PhysSpace)=>ltSecondD u i p.1 p.2.1 p.2.2):=by
  have hR:(Continuous (fun p:ℝ×PhysSpace×(κ→PhysSpace)=>p.1•particleProbeInsertion i p.2.1)):=
    continuous_fst.smul ((particleProbeInsertion i).continuous.comp (continuous_fst.comp continuous_snd))
  have hX:Continuous (fun p:ℝ×PhysSpace×(κ→PhysSpace)=>p.2.2):=continuous_snd.comp continuous_snd
  have hp:=hu.comp (hX.add hR)
  have hm:=hu.comp (hX.sub hR)
  exact (((hp.sub (hu.comp hX)).sub ((hu.comp hX).sub hm)).norm.pow 2).measurable.ennreal_ofReal

theorem lt_secondD_integral_meas (u:(κ→PhysSpace)→E)(hu:Continuous u)(i:κ):
    Measurable (fun p:ℝ×PhysSpace=>∫⁻ X,ltSecondD u i p.1 p.2 X ∂particleVolume κ):=by
  have hX:Continuous (fun p:(ℝ×PhysSpace)×(κ→PhysSpace)=>p.2):=continuous_snd
  have hA:Continuous (fun p:(ℝ×PhysSpace)×(κ→PhysSpace)=>p.1.1•particleProbeInsertion i p.1.2):=
    (continuous_fst.comp continuous_fst).smul ((particleProbeInsertion i).continuous.comp (continuous_snd.comp continuous_fst))
  have hp:=hu.comp (hX.add hA)
  have hm:=hu.comp (hX.sub hA)
  have hF:Measurable (fun p:(ℝ×PhysSpace)×(κ→PhysSpace)=>ltSecondD u i p.1.1 p.1.2 p.2):=
    (((hp.sub (hu.comp hX)).sub ((hu.comp hX).sub hm)).norm.pow 2).measurable.ennreal_ofReal
  exact Measurable.lintegral_prod_right' (ν:=particleVolume κ) hF

theorem lt_secondD_integral_eq (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)
    (i:κ)(r:ℝ)(z:PhysSpace):
    (∫⁻ X,ltSecondD u i r z X ∂particleVolume κ)=
      ENNReal.ofReal (actualSecondDiffMass u (particleProbeInsertion i z) r):=by
  unfold ltSecondD actualSecondDiffMass
  exact (ofReal_integral_eq_lintegral_ofReal (second_diff_sq_integrable u hu hc _ _) (Eventually.of_forall (fun _=>sq_nonneg _))).symm

theorem actual_high_weighted_pointwise (u:(κ→PhysSpace)→E)(hu:Continuous u)(i:κ)(r:ℝ)(hr:0<r)(X:κ→PhysSpace):
    ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2)≤
      ∫⁻ z,ltKernelWeight z*ltScaleWeight r*ltSecondD u i r z X:=by
  let d:=fun z:PhysSpace=>actualSecondDiff u (particleProbeInsertion i z) r X
  have hs:Continuous (fun z:PhysSpace=>r•particleProbeInsertion i z):=
    continuous_const.smul (particleProbeInsertion i).continuous
  have hd:Continuous d:=
    ((hu.comp (continuous_const.add hs)).sub continuous_const).sub
      (continuous_const.sub (hu.comp (continuous_const.sub hs)))
  have hw:0≤(r⁻¹)^3:=by positivity
  have hg(z:PhysSpace):0≤(1/4:ℝ)*actualLTKernel z:=mul_nonneg (by norm_num) (actual_lt_kernel_nonneg z)
  have hi:Integrable (fun z=>((1/4)*actualLTKernel z*(r⁻¹)^3)*‖d z‖^2) volume:=by
    apply ((actual_kernel_weighted_integrable (fun z=>‖d z‖^2) (hd.norm.pow 2)).const_mul ((1/4)*(r⁻¹)^3)).congr
    exact Eventually.of_forall (fun z=>by simp only [smul_eq_mul];ring)
  have hI: (∫⁻ z,ltKernelWeight z*ltScaleWeight r*ltSecondD u i r z X)=
      ENNReal.ofReal ((r⁻¹)^3*((1/4)*∫ z,actualLTKernel z*‖d z‖^2)):=by
    calc
      _=(∫⁻ z,ENNReal.ofReal (((1/4)*actualLTKernel z*(r⁻¹)^3)*‖d z‖^2)):=by
        apply lintegral_congr
        intro z
        unfold ltKernelWeight ltScaleWeight ltSecondD
        rw [ENNReal.ofReal_mul (mul_nonneg (hg z) hw),ENNReal.ofReal_mul (hg z)]
      _=_:=by
        rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun z=>mul_nonneg (mul_nonneg (hg z) hw) (sq_nonneg _)))]
        congr 1
        have he:(fun z=>((1/4)*actualLTKernel z*(r⁻¹)^3)*‖d z‖^2)=
          (fun z=>(r⁻¹)^3*((1/4)*(actualLTKernel z*‖d z‖^2))):=by funext z;ring
        rw [he,integral_const_mul,integral_const_mul]
  rw [hI]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (actual_high_pointwise_bound u hu i r X) hw)

theorem actual_high_weighted_mass (u:(κ→PhysSpace)→E)(hu:Continuous u)(i:κ)(r:ℝ)(hr:0<r):
    (∫⁻ X,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2) ∂particleVolume κ)≤
      ∫⁻ z,ltKernelWeight z*ltScaleWeight r*(∫⁻ X,ltSecondD u i r z X ∂particleVolume κ):=by
  have hX:Continuous (fun p:PhysSpace×(κ→PhysSpace)=>p.2):=continuous_snd
  have hA:Continuous (fun p:PhysSpace×(κ→PhysSpace)=>r•particleProbeInsertion i p.1):=
    continuous_const.smul ((particleProbeInsertion i).continuous.comp continuous_fst)
  have hp:=hu.comp (hX.add hA)
  have hm:=hu.comp (hX.sub hA)
  have hDr:Measurable (fun p:PhysSpace×(κ→PhysSpace)=>ltSecondD u i r p.1 p.2):=
    (((hp.sub (hu.comp hX)).sub ((hu.comp hX).sub hm)).norm.pow 2).measurable.ennreal_ofReal
  refine (lintegral_mono (actual_high_weighted_pointwise u hu i r hr)).trans_eq ?_
  let F:=fun p:(κ→PhysSpace)×PhysSpace=>ltKernelWeight p.2*ltScaleWeight r*ltSecondD u i r p.2 p.1
  have hX':Continuous (fun p:(κ→PhysSpace)×PhysSpace=>p.1):=continuous_fst
  have hA':Continuous (fun p:(κ→PhysSpace)×PhysSpace=>r•particleProbeInsertion i p.2):=
    continuous_const.smul ((particleProbeInsertion i).continuous.comp continuous_snd)
  have hp':=hu.comp (hX'.add hA')
  have hm':=hu.comp (hX'.sub hA')
  have hD':Measurable (fun p:(κ→PhysSpace)×PhysSpace=>ltSecondD u i r p.2 p.1):=
    (((hp'.sub (hu.comp hX')).sub ((hu.comp hX').sub hm')).norm.pow 2).measurable.ennreal_ofReal
  have hF:Measurable F:=((lt_kernel_weight_meas.comp measurable_snd).mul_const (ltScaleWeight r)).mul hD' 
  change (∫⁻ X,∫⁻ z,F (X,z) ∂volume ∂particleVolume κ)=_
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro z
  change (∫⁻ X,(ltKernelWeight z*ltScaleWeight r)*ltSecondD u i r z X ∂particleVolume κ)=_
  have hDfixed:Measurable (ltSecondD u i r z):=
    ((second_diff_continuous u hu (particleProbeInsertion i z) r).norm.pow 2).measurable.ennreal_ofReal
  exact lintegral_const_mul (ltKernelWeight z*ltScaleWeight r) hDfixed

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_high_weighted_pointwise
#print axioms NeutralFrohlichFock.actual_high_weighted_mass
