import ASEPFiniteRangeMarkedMixedCompensatorLocalized
import ASEPActualPalmMarkedCylinderInitialIntegratedError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeMarkedCylinderInitialIntegratedError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    ∃C:ℝ,0≤C∧∀s d:NNReal,(d:ℝ)≤1→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),
      |∫a in B,(∫v in 0..(d:ℝ),((F.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re-
        (F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re)) ∂μ|≤
       ε*(d:ℝ)+C*(d:ℝ)^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let A:= -2*(inner ℂ (actualPalmCylinderLp V g hg) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)).re
  let K:=‖actualPalmCylinderLp V g hg‖*actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D (asepFiniteRangeCylinderSupport D V))
    (asepFiniteRangeCylinderGenerator ρ D p (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))
  have hK:0≤K:=mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ _ _ _ (fun _=>false)))
  refine ⟨ε⁻¹*(|A|+K),by positivity,?_⟩
  intro s d hd B
  let X:=fun (a:(ASEPFiniteRangeMarkedRealTimePath D)) (v:ℝ)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let Z:=X
  have hF (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):|(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re|≤‖F‖:=
    (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
  have hX (a:(ASEPFiniteRangeMarkedRealTimePath D)) (v:ℝ):|X a v|≤2*‖F‖:=(abs_sub _ _).trans (by linarith [hF a (s+v.toNNReal),hF a s])
  have hXm:Measurable (Function.uncurry X):=(asepFiniteRangeMarkedJointSupTimeEvalMeasurable D s F).sub
    (((Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D F).comp (asepFiniteRangeMarkedJointRegularizationMeasurable D s)))).comp measurable_fst)
  have hZm:Measurable (Function.uncurry Z):=hXm
  have hZb (a:(ASEPFiniteRangeMarkedRealTimePath D)) (v:ℝ):|Z a v|≤2*‖F‖:=hX a v
  change |∫a in B,(∫v in 0..(d:ℝ),Z a v) ∂μ|≤_
  rw [actualPalmMarkedBoundedTimeFubini μ B (d:ℝ) d.2 Z hZm _ hZb]
  have H (v:ℝ) (hv:v∈Ioc (0:ℝ) (d:ℝ)):|∫a in B,Z a v ∂μ|≤ε+ε⁻¹*(|A|+K)*(d:ℝ):=by
    have hZint:Integrable (fun a=>Z a v) μ:=Integrable.of_bound (hZm.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hZb a v)
    have hXlp:MemLp (fun a=>X a v) 2 μ:=(asepFiniteRangeMarkedCylinderEndpointL2 D μ F (s+v.toNNReal)).sub (asepFiniteRangeMarkedCylinderEndpointL2 D μ F s)
    have hXi:Integrable (fun a=>X a v^2) μ:=(memLp_two_iff_integrable_sq hXlp.aestronglyMeasurable).mp hXlp
    have hE:=asepFiniteRangeMarkedEnvCylinderEndpointEnergyError D hD ρ hρ hρ1 p hp hpos V g hg hR s v.toNNReal
    change |(∫a,X a v^2 ∂μ)-A*(v.toNNReal:ℝ)|≤K*(v.toNNReal:ℝ)^2 at hE
    rw [Real.toNNReal_of_nonneg hv.1.le] at hE
    change |(∫a,X a v^2 ∂μ)-A*v|≤K*v^2 at hE
    have hv1:v≤1:=hv.2.trans hd
    have hXX:(∫a,X a v^2 ∂μ)≤(|A|+K)*(d:ℝ):=by
      have h1: (∫a,X a v^2 ∂μ)≤|A| *v+K*v^2:=by
        linarith [le_abs_self ((∫a,X a v^2 ∂μ)-A*v),mul_le_mul_of_nonneg_right (le_abs_self A) hv.1.le]
      have h2: v^2≤(d:ℝ):=by nlinarith [mul_nonneg hv.1.le (sub_nonneg.mpr hv1),hv.2]
      exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hv.2 (abs_nonneg A),mul_le_mul_of_nonneg_left h2 hK])
    have hP (a:(ASEPFiniteRangeMarkedRealTimePath D)):|Z a v|≤ε+ε⁻¹*(X a v)^2:=by
      have H:=actualPalmYoungAbsMul (X a v) 1 ε⁻¹ (inv_pos.mpr hε)
      simpa [Z,mul_comm,add_comm] using H
    have hQ:Integrable (fun a=>ε+ε⁻¹*(X a v)^2) μ:=(integrable_const _).add (hXi.const_mul _)
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _≤∫a in B,ε+ε⁻¹*(X a v)^2 ∂μ:=integral_mono_ae hZint.integrableOn.norm hQ.integrableOn (Eventually.of_forall fun a=>by change ‖Z a v‖≤_;rw [Real.norm_eq_abs];exact hP a)
      _≤∫a,ε+ε⁻¹*(X a v)^2 ∂μ:=setIntegral_le_integral hQ (Eventually.of_forall fun _=>by positivity)
      _≤_:=by
        rw [integral_add (integrable_const _) (hXi.const_mul _),integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul]
        nlinarith [mul_le_mul_of_nonneg_left hXX (inv_nonneg.mpr hε.le)]
  have HD:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(d:ℝ))
    (C:=ε+ε⁻¹*(|A|+K)*(d:ℝ)) (f:=fun v=>∫a in B,Z a v ∂μ) (fun v hv=>by
      rw [Real.norm_eq_abs]
      exact H v (by simpa [Set.uIoc_of_le d.2] using hv))
  rw [Real.norm_eq_abs,sub_zero] at HD
  have hdabs: |(d:ℝ)|=(d:ℝ):=abs_of_nonneg d.2
  simp only [hdabs] at HD
  exact HD.trans_eq (by ring)


#print axioms asepFiniteRangeMarkedCylinderInitialIntegratedError
end
end ASEPTwoPin
