import ASEP1DLineCylinderGeneratorLinear
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem integrable_boundedRight {α:Type*} [MeasurableSpace α] (μ:Measure α) (g f:α→ℝ)
    (hg:Integrable g μ) (hf:Measurable f) (C:ℝ) (hC:∀a,|f a|≤C):
    Integrable (fun a=>g a*f a) μ:=by
  have H:=hg.bdd_mul hf.stronglyMeasurable.aestronglyMeasurable ⟨C,fun a=>by rw [Real.norm_eq_abs];exact hC a⟩
  simpa only [mul_comm] using H
theorem weightedDynkin_integrableMultiplier {α β:Type*} [m:MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) [IsProbabilityMeasure μ] (m₀:MeasurableSpace α) (hm:m₀≤m)
    (X:α→NNReal→β) (hX:@Measurable (α×NNReal) β (@Prod.instMeasurableSpace α NNReal m _) _ (Function.uncurry X))
    (F G:β→ℝ) (hF:Measurable F) (hG:Measurable G) (C D:ℝ) (hC:∀x,|F x|≤C) (hD:∀x,|G x|≤D)
    (t:NNReal)
    (hDyn:∀B,@MeasurableSet _ m₀ B→∫a in B,(F (X a t)-F (X a 0)-∫v in 0..(t:ℝ),G (X a v.toNNReal)) ∂μ=0)
    (g:α→ℝ) (hg:@StronglyMeasurable _ _ _ m₀ g) (hgI:Integrable g μ):
    (∫a,g a*F (X a t) ∂μ)-(∫a,g a*F (X a 0) ∂μ)=
      ∫v in 0..(t:ℝ),∫a,g a*G (X a v.toNNReal) ∂μ:=by
  letI : MeasurableSpace α := m
  let h:=fun a=>F (X a t)-F (X a 0)-∫v in 0..(t:ℝ),G (X a v.toNNReal)
  have hM(v:NNReal):@Measurable α ℝ m _ (fun a=>F (X a v)):=hF.comp (hX.comp (measurable_id.prodMk measurable_const))
  have hJ:@Measurable α ℝ m _ (fun a=>∫v in 0..(t:ℝ),G (X a v.toNNReal)):=jointlyMeasurable_intervalIntegral (fun a v=>G (X a v)) (hG.comp hX) 0 t (zero_le _)
  have hJB(a:α):|∫v in 0..(t:ℝ),G (X a v.toNNReal)|≤D*(t:ℝ):=by
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ)) (C:=D) (f:=fun v=>G (X a v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact hD _)
    simpa [Real.norm_eq_abs,abs_of_nonneg (show 0≤(t:ℝ) from t.2)] using H
  have hHM:@Measurable α ℝ m _ h:=((hM t).sub (hM 0)).sub hJ
  have hHB:∀a,|h a|≤2*C+D*(t:ℝ):=fun a=>(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith [hC (X a t),hC (X a 0)])) (hJB a))
  have hHI:Integrable h μ:=Integrable.of_bound hHM.stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hHB a)
  have hW:=integrable_boundedRight μ g h hgI hHM _ hHB
  have H:=actualPalmIntegrablePastMultiplierZero hm μ h hHI hDyn g hg hW
  have hFInt(v:NNReal):Integrable (fun a=>g a*F (X a v)) μ:=integrable_boundedRight μ g _ hgI (hM v) C (fun a=>hC _)
  have hGInt:Integrable (fun a=>g a*(∫v in 0..(t:ℝ),G (X a v.toNNReal))) μ:=integrable_boundedRight μ g _ hgI hJ _ hJB
  unfold h at H
  simp_rw [mul_sub] at H
  change (∫a,((fun a=>g a*F (X a t))-(fun a=>g a*F (X a 0))) a-g a*(∫v in 0..(t:ℝ),G (X a v.toNNReal)) ∂μ)=0 at H
  rw [integral_sub ((hFInt t).sub (hFInt 0)) hGInt] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub (hFInt t) (hFInt 0)] at H
  have He:=sub_eq_zero.mp H
  simp_rw [←intervalIntegral.integral_const_mul] at He
  let ν:=volume.restrict (Ioc 0 (t:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let q:=fun (a:α) (v:ℝ)=>g a*G (X a v.toNNReal)
  have hgM:@Measurable α ℝ m _ g:=(hg.mono hm).measurable
  have hqG:Measurable (fun q:α×ℝ=>G (X q.1 q.2.toNNReal)):=
    hG.comp (hX.comp (measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)))
  have hQ:Integrable (Function.uncurry q) (μ.prod ν):=integrable_boundedRight (μ.prod ν) _ _ (hgI.comp_fst ν) hqG D (fun a=>hD _)
  have ht:0≤(t:ℝ):=t.2
  simp_rw [intervalIntegral.integral_of_le ht] at He ⊢
  change _=∫v,∫a,q a v ∂μ ∂ν
  rw [←integral_integral_swap hQ]
  exact He
#print axioms integrable_boundedRight
#print axioms weightedDynkin_integrableMultiplier
end
end ASEP1D
