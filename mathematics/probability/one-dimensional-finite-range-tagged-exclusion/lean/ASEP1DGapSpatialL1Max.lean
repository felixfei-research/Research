import ASEP1DSpatialApproxMax
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem gapSpatialL1Max_scaledLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (u:Lp ℝ 1 (gapIntegerMeasure ρ hρ hρ1))
    (hu:(∫g,u g∂gapIntegerMeasure ρ hρ hρ1)=0) (dir:Bool):
    Tendsto (fun N:ℕ=>(∫g,spatialMax (fun i g=>u (gapShift (gapShiftIndex dir i) g)) N g∂gapIntegerMeasure ρ hρ hρ1)/(N:ℝ)) atTop (𝓝 0):=by
  let μ:=gapIntegerMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=by unfold μ gapIntegerMeasure;infer_instance
  let X:=fun i g=>u (gapShift (gapShiftIndex dir i) g)
  have hX(i:ℕ):Integrable (X i) μ:=((Lp.memLp u).comp_measurePreserving (gapShiftMP ρ hρ hρ1 _)).integrable (by norm_num)
  change Tendsto (fun N:ℕ=>(∫g,spatialMax X N g∂μ)/(N:ℝ)) atTop (𝓝 0)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun N=>ha.trans_le (div_nonneg (integral_nonneg (spatialMax_nonneg X N)) (Nat.cast_nonneg _))
  · intro ε hε
    obtain ⟨F,V,C,hC,hF,hFV,hB,hMean,hE⟩:=gapL1_centeredCylinderApprox μ u (by exact hu) (ε/2) (by positivity)
    let Y:=fun i g=>F (gapShift (gapShiftIndex dir i) g)
    have hY(i:ℕ):Measurable (Y i):=hF.comp (gapShift_measurable _)
    have hYi(i:ℕ):Integrable (Y i) μ:=Integrable.of_bound (hY i).aestronglyMeasurable C (Eventually.of_forall fun g=>by rw [Real.norm_eq_abs];exact hB _)
    let R:=∑z∈V,z.natAbs
    have hR:∀z∈V,|z|≤(R:ℤ):=by
      intro z hz
      have H:z.natAbs≤R:=Finset.single_le_sum (f:=Int.natAbs) (fun i hi=>Nat.zero_le _) hz
      rw [←Int.natCast_natAbs]
      exact_mod_cast H
    have hVar(n:ℕ):(∫g,(spatialPartial Y n g)^2∂μ)≤(((4*R+1:ℕ):ℝ)*C^2)*(n:ℝ):=by
      have H:=gapCylinder_shiftVariance ρ hρ hρ1 F V hFV hF C hC hB hMean R hR dir n
      convert H using 1 <;> push_cast <;> ring
    have hLim:=spatialMax_scaledLimit μ Y hY C hC (fun i g=>hB _) (((4*R+1:ℕ):ℝ)*C^2) (by positivity) hVar
    have he(i:ℕ):(∫g,|X i g-Y i g|∂μ)≤ε/2:=by
      let f:=fun g=>|u g-F g|
      have hf: AEStronglyMeasurable f μ:=by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((Lp.memLp u).aestronglyMeasurable.sub hF.aestronglyMeasurable).norm
      have H: (∫g,f (gapShift (gapShiftIndex dir i) g)∂μ)=∫g,f g∂μ:=by
        have hf2:AEStronglyMeasurable f (Measure.map (gapShift (gapShiftIndex dir i)) μ):=by rw [(gapShiftMP ρ hρ hρ1 _).map_eq];exact hf
        calc
          _=∫g,f g∂Measure.map (gapShift (gapShiftIndex dir i)) μ:=(integral_map (gapShift_measurable _).aemeasurable hf2).symm
          _=_:=by rw [(gapShiftMP ρ hρ hρ1 _).map_eq]
      exact H.le.trans hE.le
    filter_upwards [(tendsto_order.1 hLim).2 (ε/2) (by positivity),eventually_ge_atTop (1:ℕ)] with n hn hn1
    have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have E:=spatialMax_expected_difference μ X Y hX hYi (ε/2) he n
    apply (div_lt_iff₀ hn0).2
    have H: (∫g,spatialMax Y n g∂μ)<(ε/2)*(n:ℝ):=(div_lt_iff₀ hn0).1 hn
    linarith
#print axioms gapSpatialL1Max_scaledLimit
end
end ASEP1D
