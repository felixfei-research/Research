import FrohlichActualScaleLower
import FrohlichActualHighScaleEnergy
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def actualWeightedHighSlice (u:(κ→PhysSpace)→E)(i:κ)(r:ℝ)(x:PhysSpace):ℝ≥0∞:=
  ∫⁻ t:{j:κ//j≠i}→PhysSpace,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r ((splitOne i).symm (x,t))‖^2) ∂particleVolume {j:κ//j≠i}

theorem actual_weighted_high_slice_meas (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(i:κ):
    Measurable (fun p:ℝ×PhysSpace=>actualWeightedHighSlice u i p.1 p.2):=by
  let J:=fun p:(ℝ×PhysSpace)×({j:κ//j≠i}→PhysSpace)=>(p.1.1,(splitOne i).symm (p.1.2,p.2))
  have hJ:Continuous J:=(continuous_fst.comp continuous_fst).prodMk
    ((coordinate_split_inv_continuous i).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hC:Continuous (fun p:(ℝ×PhysSpace)×({j:κ//j≠i}→PhysSpace)=>actualLTHigh u i p.1.1 ((splitOne i).symm (p.1.2,p.2))):=
    (actual_high_joint_continuous u hu hc i).comp hJ
  have hR:Measurable (fun p:(ℝ×PhysSpace)×({j:κ//j≠i}→PhysSpace)=>(p.1.1⁻¹)^3):=
    ((measurable_fst.comp measurable_fst).inv.pow_const 3)
  have hF:Measurable (fun p:(ℝ×PhysSpace)×({j:κ//j≠i}→PhysSpace)=>
    ENNReal.ofReal ((p.1.1⁻¹)^3*‖actualLTHigh u i p.1.1 ((splitOne i).symm (p.1.2,p.2))‖^2)):=
    (hR.mul (hC.norm.pow 2).measurable).ennreal_ofReal
  exact Measurable.lintegral_prod_right' (ν:=particleVolume {j:κ//j≠i}) hF

theorem actual_weighted_high_slice_eq (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(i:κ)
    (r:ℝ)(hr:0<r)(x:PhysSpace):
    actualWeightedHighSlice u i r x=ENNReal.ofReal ((r⁻¹)^3*actualSliceMass (actualLTHigh u i r) i x):=by
  have hC:Continuous (actualLTHigh u i r):=(actual_high_joint_continuous u hu hc i).comp (continuous_const.prodMk continuous_id)
  have hS:Continuous (actualSlice (actualLTHigh u i r) i x):=actual_slice_continuous _ hC _ _
  have hK:HasCompactSupport (actualSlice (actualLTHigh u i r) i x):=
    actual_slice_compact _ (actual_high_compact u hc i r) _ _
  have hI:Integrable (fun t=>‖actualSlice (actualLTHigh u i r) i x t‖^2) (particleVolume {j:κ//j≠i}):=
    (hS.norm.pow 2).integrable_of_hasCompactSupport (hK.norm.comp_left (g:=fun x:ℝ=>x^2) (by simp))
  change (∫⁻ t,ENNReal.ofReal ((r⁻¹)^3*‖actualSlice (actualLTHigh u i r) i x t‖^2) ∂particleVolume {j:κ//j≠i})=_
  rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul ((r⁻¹)^3)) (Eventually.of_forall (fun _=>mul_nonneg (by positivity) (sq_nonneg _))),
    integral_const_mul]
  rfl

theorem actual_weighted_high_slice_mass (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(i:κ)(r:ℝ):
    (∫⁻ x,actualWeightedHighSlice u i r x)=
      ∫⁻ X,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2) ∂particleVolume κ:=by
  let F:=fun X:κ→PhysSpace=>ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2)
  have hF:Measurable F:=(continuous_const.mul
      (((actual_high_joint_continuous u hu hc i).comp (continuous_const.prodMk continuous_id)).norm.pow 2)).measurable.ennreal_ofReal
  have H:Measurable (fun p:PhysSpace×({j:κ//j≠i}→PhysSpace)=>F ((splitOne i).symm p)):=
    hF.comp (splitOne i).symm.measurable
  have hs:=(splitOne_volume i).symm (splitOne i)
  rw [←hs.lintegral_comp_emb (splitOne i).symm.measurableEmbedding F,lintegral_prod _ H.aemeasurable]
  rfl

theorem actual_weighted_high_density_total (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u):
    (∫⁻ x:PhysSpace,∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal ((r⁻¹)^3*actualLTHighDensity u r x))=
      ∑ i:κ,actualLTHighEnergy u i:=by
  let σ:Measure ℝ:=volume.restrict (Ioi 0)
  let F:=fun p:ℝ×PhysSpace=>∑ i:κ,actualWeightedHighSlice u i p.1 p.2
  have hf:Measurable F:=Finset.measurable_sum _ (fun i _=>actual_weighted_high_slice_meas u hu hc i)
  have hEq(r:ℝ)(hr:0<r)(x:PhysSpace):
      ENNReal.ofReal ((r⁻¹)^3*actualLTHighDensity u r x)=F (r,x):=by
    unfold actualLTHighDensity F
    simp_rw [actual_weighted_high_slice_eq u hu hc _ r hr x,Finset.mul_sum]
    exact ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (by positivity) (actual_slice_mass_nonneg _ _ _))
  calc
    _=(∫⁻ x:PhysSpace,∫⁻ r,F (r,x) ∂σ):=by
      apply lintegral_congr
      intro x
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=volume)] with r hr
      exact hEq r hr x
    _=(∫⁻ r,∫⁻ x:PhysSpace,F (r,x) ∂volume ∂σ):=by
      symm
      exact lintegral_lintegral_swap hf.aemeasurable
    _=_:=by
      unfold F
      have hx(r:ℝ): (∫⁻ x:PhysSpace,∑ i:κ,actualWeightedHighSlice u i r x)=
          ∑ i:κ,∫⁻ X,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2) ∂particleVolume κ:=by
        have hM(i:κ):Measurable (fun x:PhysSpace=>actualWeightedHighSlice u i r x):=
          (actual_weighted_high_slice_meas u hu hc i).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_finset_sum (f:=fun i x=>actualWeightedHighSlice u i r x) _ (fun i _=>hM i)]
        simp_rw [actual_weighted_high_slice_mass u hu hc]
      simp_rw [hx]
      have hi(i:κ):Measurable (fun r:ℝ=>∫⁻ X,ENNReal.ofReal ((r⁻¹)^3*‖actualLTHigh u i r X‖^2) ∂particleVolume κ):=by
        have hM:Measurable (fun p:ℝ×(κ→PhysSpace)=>ENNReal.ofReal ((p.1⁻¹)^3*‖actualLTHigh u i p.1 p.2‖^2)):=
          ((measurable_fst.inv.pow_const 3).mul ((actual_high_joint_continuous u hu hc i).norm.pow 2).measurable).ennreal_ofReal
        exact Measurable.lintegral_prod_right' (ν:=particleVolume κ) hM
      rw [lintegral_finset_sum _ (fun i _=>hi i)]
      rfl

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_weighted_high_density_total
