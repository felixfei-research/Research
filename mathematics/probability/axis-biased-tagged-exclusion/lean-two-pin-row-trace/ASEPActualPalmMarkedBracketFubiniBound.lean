import ASEPActualPalmMarkedBracketIntegratedIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedBoundedTimeFubini {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsFiniteMeasure μ] (B:Set Ω) (d:ℝ) (hd:0≤d)
    (f:Ω→ℝ→ℝ) (hf:Measurable (Function.uncurry f)) (C:ℝ) (hC:∀a v,|f a v|≤C):
    (∫a in B,(∫v in 0..d,f a v) ∂μ)=∫v in 0..d,(∫a in B,f a v ∂μ):=by
  simp only [intervalIntegral.integral_of_le hd]
  haveI:IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) d)):=by infer_instance
  have hJ:Integrable (Function.uncurry f) ((μ.restrict B).prod (volume.restrict (Ioc (0:ℝ) d))):=
    Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hC z.1 z.2)
  exact integral_integral_swap hJ

theorem actualPalmMarkedBracketCorrectionIntegralBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    ∃C:ℝ,0≤C∧∀s d:NNReal,(d:ℝ)≤1→∀B:Set ActualPalmMarkedRealTimePath,
      |∫a in B,(∫v in 0..(d:ℝ),2*((F.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re-
        (F.1 (actualPalmMarkedJointRegularization a s)).re)*(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) ∂μ|≤
       ε*‖G‖^2*(d:ℝ)+C*(d:ℝ)^2:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let A:= -2*(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re
  let K:=‖actualPalmCylinderLp V g hg‖*actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport (actualPalmCylinderSupport V))
    (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))
  have hK:0≤K:=mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ _ _ _ (fun _=>false)))
  refine ⟨ε⁻¹*(|A|+K),by positivity,?_⟩
  intro s d hd B
  let X:=fun (a:ActualPalmMarkedRealTimePath) (v:ℝ)=>(F.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
  let Y:=fun (a:ActualPalmMarkedRealTimePath) (v:ℝ)=>(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re
  let Z:=fun (a:ActualPalmMarkedRealTimePath) (v:ℝ)=>2*X a v*Y a v
  have hF (a:ActualPalmMarkedRealTimePath) (t:NNReal):|(F.1 (actualPalmMarkedJointRegularization a t)).re|≤‖F‖:=
    (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
  have hG (a:ActualPalmMarkedRealTimePath) (v:ℝ):|Y a v|≤‖G‖:=
    (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _)
  have hX (a:ActualPalmMarkedRealTimePath) (v:ℝ):|X a v|≤2*‖F‖:=(abs_sub _ _).trans (by linarith [hF a (s+v.toNNReal),hF a s])
  have hXm:Measurable (Function.uncurry X):=(actualPalmMarkedJointSupTimeEvalMeasurable s F).sub
    (((Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable F).comp (actualPalmMarkedJointRegularizationMeasurable s)))).comp measurable_fst)
  have hYm:Measurable (Function.uncurry Y):=actualPalmMarkedJointSupTimeEvalMeasurable s G
  have hZm:Measurable (Function.uncurry Z):=(measurable_const.mul hXm).mul hYm
  have hZb (a:ActualPalmMarkedRealTimePath) (v:ℝ):|Z a v|≤2*(2*‖F‖)*‖G‖:=by
    unfold Z;rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hX a v) (by norm_num)) (hG a v) (abs_nonneg _) (by positivity)
  change |∫a in B,(∫v in 0..(d:ℝ),Z a v) ∂μ|≤_
  rw [actualPalmMarkedBoundedTimeFubini μ B (d:ℝ) d.2 Z hZm _ hZb]
  have H (v:ℝ) (hv:v∈Ioc (0:ℝ) (d:ℝ)):|∫a in B,Z a v ∂μ|≤ε*‖G‖^2+ε⁻¹*(|A|+K)*(d:ℝ):=by
    have hZint:Integrable (fun a=>Z a v) μ:=Integrable.of_bound (hZm.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hZb a v)
    have hXlp:MemLp (fun a=>X a v) 2 μ:=(actualPalmMarkedCylinderEndpointL2 μ F (s+v.toNNReal)).sub (actualPalmMarkedCylinderEndpointL2 μ F s)
    have hXi:Integrable (fun a=>X a v^2) μ:=(memLp_two_iff_integrable_sq hXlp.aestronglyMeasurable).mp hXlp
    have hE:=actualPalmMarkedEnvCylinderEndpointEnergyError ρ hρ hρ1 p hp hpos V g hg hR s v.toNNReal
    change |(∫a,X a v^2 ∂μ)-A*(v.toNNReal:ℝ)|≤K*(v.toNNReal:ℝ)^2 at hE
    rw [Real.toNNReal_of_nonneg hv.1.le] at hE
    change |(∫a,X a v^2 ∂μ)-A*v|≤K*v^2 at hE
    have hv1:v≤1:=hv.2.trans hd
    have hXX:(∫a,X a v^2 ∂μ)≤(|A|+K)*(d:ℝ):=by
      have h1: (∫a,X a v^2 ∂μ)≤|A| *v+K*v^2:=by
        linarith [le_abs_self ((∫a,X a v^2 ∂μ)-A*v),mul_le_mul_of_nonneg_right (le_abs_self A) hv.1.le]
      have h2: v^2≤(d:ℝ):=by nlinarith [mul_nonneg hv.1.le (sub_nonneg.mpr hv1),hv.2]
      exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hv.2 (abs_nonneg A),mul_le_mul_of_nonneg_left h2 hK])
    have hP (a:ActualPalmMarkedRealTimePath):|Z a v|≤ε*‖G‖^2+ε⁻¹*(X a v)^2:=by
      have h1:|Z a v|≤2* |X a v| *‖G‖:=by
        unfold Z;rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        exact mul_le_mul_of_nonneg_left (hG a v) (by positivity)
      apply h1.trans
      have HH:ε*(2* |X a v| *‖G‖)≤ε*(ε*‖G‖^2+ε⁻¹*(X a v)^2):=by
        rw [mul_add,←mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne',one_mul,←sq_abs (X a v)]
        nlinarith [sq_nonneg (ε*‖G‖- |X a v|)]
      exact le_of_mul_le_mul_left HH hε
    have hQ:Integrable (fun a=>ε*‖G‖^2+ε⁻¹*(X a v)^2) μ:=(integrable_const _).add (hXi.const_mul _)
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _≤∫a in B,ε*‖G‖^2+ε⁻¹*(X a v)^2 ∂μ:=integral_mono_ae hZint.integrableOn.norm hQ.integrableOn (Eventually.of_forall fun a=>by change ‖Z a v‖≤_;rw [Real.norm_eq_abs];exact hP a)
      _≤∫a,ε*‖G‖^2+ε⁻¹*(X a v)^2 ∂μ:=setIntegral_le_integral hQ (Eventually.of_forall fun _=>by positivity)
      _≤_:=by
        rw [integral_add (integrable_const _) (hXi.const_mul _),integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul]
        nlinarith [mul_le_mul_of_nonneg_left hXX (inv_nonneg.mpr hε.le)]
  have HD:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(d:ℝ))
    (C:=ε*‖G‖^2+ε⁻¹*(|A|+K)*(d:ℝ)) (f:=fun v=>∫a in B,Z a v ∂μ) (fun v hv=>by
      rw [Real.norm_eq_abs]
      exact H v (by simpa [Set.uIoc_of_le d.2] using hv))
  rw [Real.norm_eq_abs,sub_zero] at HD
  have hdabs: |(d:ℝ)|=(d:ℝ):=abs_of_nonneg d.2
  simp only [hdabs] at HD
  exact HD.trans_eq (by ring)

#print axioms actualPalmMarkedBoundedTimeFubini
#print axioms actualPalmMarkedBracketCorrectionIntegralBound
end
end ASEPTwoPin
