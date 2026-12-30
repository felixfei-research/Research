import ASEP1DLabPiecewiseSymmetricL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem particleLab_movingTerminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal) (G:ℝ→(ℤ→Bool)→ℝ)
    (hG:Measurable (Function.uncurry G)) (C A:ℝ) (hC:∀v η,|G v η|≤C)
    (hA:∀v,∫η,G v η ^ 2 ∂palmMeasure ρ hρ hρ1≤A):
    ρ*(∫a,(∫v in (0:ℝ)..(T:ℝ),G v (actualLabOccupation S a v.toNNReal))^2∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)^2*A:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>G v (actualLabOccupation S a v.toNNReal)
  let ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let Q:=fun a=>(T:ℝ)*(∫v in (0:ℝ)..(T:ℝ),(f a v)^2)
  let P:=fun a=>∫v in (0:ℝ)..(T:ℝ),f a v
  have hq:Measurable (Function.uncurry f):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    exact hG.comp (measurable_snd.prodMk ((actualLabOccupation_jointMeasurable S).comp Hm))
  have hQ:∀a,0≤Q a:=fun a=>mul_nonneg (NNReal.coe_nonneg T) (intervalIntegral.integral_nonneg (NNReal.coe_nonneg T) (fun _ _=>sq_nonneg _))
  have hQI:Integrable Q μ:=by
    have hProd:Integrable (fun q=>(f q.1 q.2)^2) (μ.prod ν):=by
      apply Integrable.of_bound (hq.pow_const 2).stronglyMeasurable.aestronglyMeasurable (C^2)
      exact Eventually.of_forall fun q=>by
        change ‖(f q.1 q.2)^2‖≤C^2
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (f q.1 q.2)]
        exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hC q.2 (actualLabOccupation S q.1 q.2.toNNReal)))).mpr (hC _ _)
    unfold Q
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
    exact hProd.integral_prod_left.const_mul _
  have HP:Measurable P:=by
    unfold P
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
    exact (StronglyMeasurable.integral_prod_right (ν:=ν) hq.stronglyMeasurable).measurable
  have hPI:Integrable (fun a=>P a^2) μ:=by
    apply Integrable.of_bound (HP.pow_const 2).stronglyMeasurable.aestronglyMeasurable ((C*(T:ℝ))^2)
    exact Eventually.of_forall fun a=>by
      change ‖(P a)^2‖≤_
      have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=C) (f:=f a) (fun v hv=>by rw [Real.norm_eq_abs];exact hC _ _)
      rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg T)] at H
      change ‖P a‖≤_ at H
      rw [Real.norm_eq_abs] at H
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (P a)]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans H)).mpr H
  have H:=particleLab_movingSqBound S hS hSym ρ hρ hρ1 p hp hpos T G hG C A hC hA
  have hE:ρ*(∫a,Q a∂μ)≤(T:ℝ)^2*A:=by
    unfold Q
    rw [integral_const_mul,←mul_assoc,mul_comm ρ (T:ℝ),mul_assoc]
    calc
      _≤(T:ℝ)*((T:ℝ)*A):=mul_le_mul_of_nonneg_left H (NNReal.coe_nonneg T)
      _=_:=by ring
  have hP:∀a,P a^2≤Q a:=by
    intro a
    have hf:Measurable (f a):=hq.comp (measurable_const.prodMk measurable_id)
    exact bounded_movingIntegral_envelope T (f a) hf C (fun v=>hC _ _) T le_rfl
  exact (mul_le_mul_of_nonneg_left (integral_mono hPI hQI hP) hρ.le).trans hE
theorem labPieceActual_terminalCrudeL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→LineCylinderSpace) (d:ℝ) (hd:0≤d)
    (hD:∀i∈Finset.range n,‖lineCylinderToLp ρ hρ hρ1 (F i)‖≤d) (T:NNReal):
    ρ*(∫a,(labPieceActual S (fun i=>(F i).1) τ n T a)^2∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)^2*d^2:=by
  let G:=fun i=>(F i).1
  have hGM(i:ℕ):Measurable (G i):=(F i).2.1
  have H:∀i,∃C:ℝ,∀η,|G i η|≤C:=fun i=>(F i).2.2.1
  choose C hC using H
  let B:=∑i∈Finset.range n,C i
  have hC0(i:ℕ):0≤C i:=(abs_nonneg _).trans (hC i default)
  have hB:0≤B:=Finset.sum_nonneg fun i _=>hC0 i
  have hB1:∀i∈Finset.range n,∀η,|G i η|≤B:=fun i hi η=>(hC i η).trans (Finset.single_le_sum (fun j _=>hC0 j) hi)
  have hA:∀i∈Finset.range n,(∫η,G i η^2∂palmMeasure ρ hρ hρ1)≤d^2:=by
    intro i hi
    change (∫η,(F i).1 η^2∂palmMeasure ρ hρ hρ1)≤_
    rw [←lineCylinderLp_normSq]
    exact (sq_le_sq₀ (norm_nonneg _) hd).mpr (hD i hi)
  change ρ*(∫a,(labPieceActual S G τ n T a)^2∂pathLaw S ρ hρ hρ1 p hp)≤_
  simp_rw [labPieceActual_stepIntegral S G hGM C hC τ hτ n]
  exact particleLab_movingTerminalL2 S hS hSym ρ hρ hρ1 p hp hpos T (labPieceStepState τ n G)
    (labPieceStepState_measurable τ n G hGM) B (d^2) (labPieceStepState_bound τ hτ n G B hB hB1)
    (labPieceStepState_staticSqBound τ hτ n G ρ hρ hρ1 (d^2) (sq_nonneg _) hA)
#print axioms particleLab_movingTerminalL2
#print axioms labPieceActual_terminalCrudeL2
end
end ASEP1D
