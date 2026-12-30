import ASEP1DLabPieceStepIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem particleLab_movingCrudeMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal) (G:ℝ→(ℤ→Bool)→ℝ)
    (hG:Measurable (Function.uncurry G)) (C A:ℝ) (hC:∀v η,|G v η|≤C)
    (hA:∀v,∫η,G v η ^ 2 ∂palmMeasure ρ hρ hρ1≤A) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |∫v in (0:ℝ)..(t:ℝ),G v (actualLabOccupation S a v.toNNReal)|}≤
      ENNReal.ofReal ((T:ℝ)^2*A/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>G v (actualLabOccupation S a v.toNNReal)
  let ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let Q:=fun a=>(T:ℝ)*(∫v in (0:ℝ)..(T:ℝ),(f a v)^2)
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
  have H:=particleLab_movingSqBound S hS hSym ρ hρ hρ1 p hp hpos T G hG C A hC hA
  have hE:ρ*(∫a,Q a∂μ)≤(T:ℝ)^2*A:=by
    unfold Q
    rw [integral_const_mul,←mul_assoc,mul_comm ρ (T:ℝ),mul_assoc]
    calc
      _≤(T:ℝ)*((T:ℝ)*A):=mul_le_mul_of_nonneg_left H (NNReal.coe_nonneg T)
      _=_:=by ring
  have hInc:{a|∃t:NNReal,t≤T∧ε < |∫v in (0:ℝ)..(t:ℝ),f a v|}⊆{a|ε^2≤Q a}:=by
    intro a ha
    obtain ⟨t,ht,h⟩:=ha
    have hf:Measurable (f a):=hq.comp (measurable_const.prodMk measurable_id)
    have Hv:=bounded_movingIntegral_envelope T (f a) hf C (fun v=>hC _ _) t ht
    change (∫v in (0:ℝ)..(t:ℝ),f a v)^2≤Q a at Hv
    change ε^2≤Q a
    exact ((sq_le_sq₀ hε.le (abs_nonneg _)).mpr h.le).trans (by simpa only [sq_abs] using Hv)
  have H:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hQ) hQI (ε^2)
  have Hm:ρ*(μ.real {a|ε^2≤Q a})≤(T:ℝ)^2*A/ε^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    have H1:=mul_le_mul_of_nonneg_left H hρ.le
    have H2:=H1.trans hE
    nlinarith only [H2]
  apply (mul_le_mul_left' (measure_mono hInc) _).trans
  have HH:=ENNReal.ofReal_le_ofReal Hm
  rw [ENNReal.ofReal_mul hρ.le,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at HH
  exact HH
theorem labPieceActual_crudeMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→LineCylinderSpace) (d:ℝ) (hd:0≤d)
    (hD:∀i∈Finset.range n,‖lineCylinderToLp ρ hρ hρ1 (F i)‖≤d) (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labPieceActual S (fun i=>(F i).1) τ n t a|}≤
      ENNReal.ofReal ((T:ℝ)^2*d^2/ε^2):=by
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
  change ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labPieceActual S G τ n t a|}≤_
  simp_rw [labPieceActual_stepIntegral S G hGM C hC τ hτ n]
  exact particleLab_movingCrudeMaximal S hS hSym ρ hρ hρ1 p hp hpos T (labPieceStepState τ n G)
    (labPieceStepState_measurable τ n G hGM) B (d^2) (labPieceStepState_bound τ hτ n G B hB hB1)
    (labPieceStepState_staticSqBound τ hτ n G ρ hρ hρ1 (d^2) (sq_nonneg _) hA) ε hε
#print axioms particleLab_movingCrudeMaximal
#print axioms labPieceActual_crudeMaximal
end
end ASEP1D
