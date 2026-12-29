import ASEPFiniteRangeMarkedEnvironmentAdaptedIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedSupIntegratedAdd (D:Finset Site) (G:(asepFiniteRangeMarkedSupClosure D)) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedSupIntegrated D G 0 s a+asepFiniteRangeMarkedSupIntegrated D G s d a=
      asepFiniteRangeMarkedSupIntegrated D G 0 (s+d) a:=by
  let f:=fun v:ℝ=>(G.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re
  have hf:Measurable f:=by
    have H:Measurable (fun v:ℝ=>(G.1 (asepFiniteRangeMarkedJointRegularization D a ((0:NNReal)+v.toNNReal))).re):=
      (asepFiniteRangeMarkedJointSupTimeEvalMeasurable D 0 G).comp (measurable_const.prodMk measurable_id)
    simpa only [zero_add] using H
  have hI:∀u v:ℝ,u≤v→IntervalIntegrable f volume u v:=by
    intro u v huv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun r=>by
        rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  have hE:asepFiniteRangeMarkedSupIntegrated D G s d a=∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v:=by
    unfold asepFiniteRangeMarkedSupIntegrated
    calc
      _=∫v in 0..(d:ℝ),f ((s:ℝ)+v):=by
        apply intervalIntegral.integral_congr
        intro v hv
        have hd:0≤(d:ℝ):=d.2
        rw [uIcc_of_le hd] at hv
        change (G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re=(G.1 (asepFiniteRangeMarkedJointRegularization D a ((s:ℝ)+v).toNNReal)).re
        rw [Real.toNNReal_add (r:=(s:ℝ)) (p:=v) s.2 hv.1,Real.toNNReal_coe]
      _=_:=by simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a:=0) (b:=(d:ℝ)) f (s:ℝ)
  rw [hE]
  unfold asepFiniteRangeMarkedSupIntegrated
  simp only [zero_add,NNReal.coe_add]
  change (∫v in 0..(s:ℝ),f v)+(∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v)=∫v in 0..((s:ℝ)+(d:ℝ)),f v
  exact intervalIntegral.integral_add_adjacent_intervals (hI 0 s s.2) (hI (s:ℝ) ((s:ℝ)+(d:ℝ)) (le_add_of_nonneg_right d.2))

def asepFiniteRangeMarkedEnvMartingale (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  (F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
    asepFiniteRangeMarkedAdaptedSupIntegral D G t a

theorem asepFiniteRangeMarkedEnvMartingaleAdapted (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedEnvMartingale D ρ p V g t):=by
  letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  have hf:∀s:NNReal,s≤t→Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re):=
    fun s hs=>Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D F).comp (asepFiniteRangeMarkedNaturalPastEvaluation D t s hs))
  exact ((hf t le_rfl).stronglyMeasurable.sub (hf 0 (zero_le _)).stronglyMeasurable).sub (asepFiniteRangeMarkedAdaptedSupIntegralMeasurable D G t)

theorem asepFiniteRangeMarkedEnvMartingaleIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (asepFiniteRangeMarkedEnvMartingale D ρ p V g t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have H:=asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  have H':asepFiniteRangeMarkedAdaptedSupIntegral D (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)) t
      =ᶠ[ae μ] asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)) 0 t:=by
    filter_upwards [H] with a ha
    exact ha t
  exact ((asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ _ _).sub (asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ _ _)).sub
      ((asepFiniteRangeMarkedSupIntegratedIntegrable D μ _ _ _).congr H'.symm)

theorem asepFiniteRangeMarkedEnvMartingaleIncrementAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀s d:NNReal,
      asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a=
      asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a:=by
  filter_upwards [asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a ha
  intro s d
  unfold asepFiniteRangeMarkedEnvMartingale asepFiniteRangeMarkedEnvDynkinIncrement
  dsimp only
  rw [ha (s+d),ha s,←asepFiniteRangeMarkedSupIntegratedAdd D _ s d a]
  ring

theorem asepFiniteRangeMarkedEnvCylinderMartingale (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (asepFiniteRangeMarkedEnvMartingale D ρ p V g t))∧
    (∀t,Integrable (asepFiniteRangeMarkedEnvMartingale D ρ p V g t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))∧
    ∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→
      (∫a in B,asepFiniteRangeMarkedEnvMartingale D ρ p V g t a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ∫a in B,asepFiniteRangeMarkedEnvMartingale D ρ p V g s a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=by
  refine ⟨asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g,asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g,?_⟩
  intro s t hst B hB
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let d:=t-s
  have ht:s+d=t:=add_tsub_cancel_of_le hst
  have H:=asepFiniteRangeMarkedNaturalPastEnvDynkin D ρ hρ hρ1 p hp hpos V g hG s d B hB
  have He':(fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a)=ᶠ[ae μ]
      asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d:=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
    exact ha s d
  have He:=ae_restrict_of_ae (s:=B) He'
  have HI: (∫a in B,asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a ∂μ)=0:=
    (integral_congr_ae He).trans H
  have h1:Integrable (asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d)) (μ.restrict B):=(asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g _).integrableOn
  have h2:Integrable (asepFiniteRangeMarkedEnvMartingale D ρ p V g s) (μ.restrict B):=(asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g _).integrableOn
  have Hsub:=integral_sub h1 h2
  exact sub_eq_zero.mp (by simpa only [ht] using Hsub.symm.trans HI)

#print axioms asepFiniteRangeMarkedSupIntegratedAdd
#print axioms asepFiniteRangeMarkedEnvMartingaleAdapted
#print axioms asepFiniteRangeMarkedEnvMartingaleIntegrable
#print axioms asepFiniteRangeMarkedEnvMartingaleIncrementAE
#print axioms asepFiniteRangeMarkedEnvCylinderMartingale
end
end ASEPTwoPin
