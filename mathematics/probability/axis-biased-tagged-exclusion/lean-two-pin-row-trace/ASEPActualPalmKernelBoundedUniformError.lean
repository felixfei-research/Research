import ASEPActualPalmMarkedRegularizedPairLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmKernelBoundedUniformError {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) [IsProbabilityMeasure μ] (K:Kernel α β) [IsMarkovKernel K]
    (f:α×β→ℝ) (g:α→ℝ) (hf:Measurable f) (hg:Measurable g)
    (B C:ℝ) (hB:0≤B) (hC:0≤C) (hfB:∀z,|f z|≤B) (hgB:∀a,|g a|≤B)
    (herror:∀a,|(∫b,f (a,b) ∂K a)-g a|≤C):
    |(∫z,f z ∂μ.compProd K)-(∫a,g a ∂μ)|≤C:=by
  haveI:IsProbabilityMeasure (μ.compProd K):=inferInstance
  let D:=B+C
  have hD:0≤D:=add_nonneg hB hC
  have IF:Integrable f (μ.compProd K):=Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hfB z)
  have IG:Integrable g μ:=Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hgB a)
  have hF:∀z,0≤D+f z:=fun z=>by linarith [neg_abs_le (f z),hfB z]
  have hG1:∀a,0≤D+g a-C:=fun a=>by linarith [neg_abs_le (g a),hgB a]
  have hG2:∀a,0≤D+g a+C:=fun a=>by linarith [neg_abs_le (g a),hgB a]
  have IF':Integrable (fun z=>D+f z) (μ.compProd K):=(integrable_const D).add IF
  have IG1:Integrable (fun a=>D+g a-C) μ:=((integrable_const D).add IG).sub (integrable_const C)
  have IG2:Integrable (fun a=>D+g a+C) μ:=((integrable_const D).add IG).add (integrable_const C)
  have hMeas:Measurable (fun z=>ENNReal.ofReal (D+f z)):=ENNReal.measurable_ofReal.comp (measurable_const.add hf)
  have hs:∀a, (∫⁻b,ENNReal.ofReal (D+f (a,b)) ∂K a)=ENNReal.ofReal (D+∫b,f (a,b) ∂K a):=by
    intro a
    haveI:IsProbabilityMeasure (K a):=inferInstance
    have hi:Integrable (fun b=>f (a,b)) (K a):=Integrable.of_bound
      (hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable B
      (Eventually.of_forall fun b=>by rw [Real.norm_eq_abs];exact hfB _)
    have hI:Integrable (fun b=>D+f (a,b)) (K a):=(integrable_const D).add hi
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun b=>hF (a,b)),
      integral_add (integrable_const D) hi,integral_const,measureReal_univ_eq_one,one_smul]
  have H1:ENNReal.ofReal (∫a,D+g a-C ∂μ)≤ENNReal.ofReal (∫z,D+f z ∂μ.compProd K):=by
    rw [ofReal_integral_eq_lintegral_ofReal IG1 (Eventually.of_forall hG1),ofReal_integral_eq_lintegral_ofReal IF' (Eventually.of_forall hF),
      Measure.lintegral_compProd (μ:=μ) (κ:=K) hMeas]
    apply lintegral_mono
    intro a
    change ENNReal.ofReal (D+g a-C)≤(∫⁻b,ENNReal.ofReal (D+f (a,b)) ∂K a)
    rw [hs]
    exact ENNReal.ofReal_le_ofReal (by have H:=(abs_le.mp (herror a)).1;linarith)
  have H2:ENNReal.ofReal (∫z,D+f z ∂μ.compProd K)≤ENNReal.ofReal (∫a,D+g a+C ∂μ):=by
    rw [ofReal_integral_eq_lintegral_ofReal IF' (Eventually.of_forall hF),ofReal_integral_eq_lintegral_ofReal IG2 (Eventually.of_forall hG2),
      Measure.lintegral_compProd (μ:=μ) (κ:=K) hMeas]
    apply lintegral_mono
    intro a
    change (∫⁻b,ENNReal.ofReal (D+f (a,b)) ∂K a)≤ENNReal.ofReal (D+g a+C)
    rw [hs]
    exact ENNReal.ofReal_le_ofReal (by have H:=(abs_le.mp (herror a)).2;linarith)
  have H1':(∫a,D+g a-C ∂μ)≤∫z,D+f z ∂μ.compProd K:=by
    simpa only [ENNReal.toReal_ofReal (integral_nonneg hG1),ENNReal.toReal_ofReal (integral_nonneg hF)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H1
  have H2':(∫z,D+f z ∂μ.compProd K)≤∫a,D+g a+C ∂μ:=by
    simpa only [ENNReal.toReal_ofReal (integral_nonneg hF),ENNReal.toReal_ofReal (integral_nonneg hG2)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H2
  have IG0:Integrable (fun a=>D+g a) μ:=(integrable_const D).add IG
  rw [integral_sub IG0 (integrable_const C),integral_add (integrable_const D) IG,
    integral_add (integrable_const D) IF] at H1'
  rw [integral_add (integrable_const D) IF,integral_add IG0 (integrable_const C),integral_add (integrable_const D) IG] at H2'
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at H1' H2'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms actualPalmKernelBoundedUniformError
end
end ASEPTwoPin
