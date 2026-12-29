import ASEPActualPalmMarkedEnvironmentAdaptedIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedSupIntegratedAdd (G:actualPalmMarkedSupClosure) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedSupIntegrated G 0 s a+actualPalmMarkedSupIntegrated G s d a=
      actualPalmMarkedSupIntegrated G 0 (s+d) a:=by
  let f:=fun v:ℝ=>(G.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re
  have hf:Measurable f:=by
    have H:Measurable (fun v:ℝ=>(G.1 (actualPalmMarkedJointRegularization a ((0:NNReal)+v.toNNReal))).re):=
      (actualPalmMarkedJointSupTimeEvalMeasurable 0 G).comp (measurable_const.prodMk measurable_id)
    simpa only [zero_add] using H
  have hI:∀u v:ℝ,u≤v→IntervalIntegrable f volume u v:=by
    intro u v huv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun r=>by
        rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  have hE:actualPalmMarkedSupIntegrated G s d a=∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v:=by
    unfold actualPalmMarkedSupIntegrated
    calc
      _=∫v in 0..(d:ℝ),f ((s:ℝ)+v):=by
        apply intervalIntegral.integral_congr
        intro v hv
        have hd:0≤(d:ℝ):=d.2
        rw [uIcc_of_le hd] at hv
        change (G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re=(G.1 (actualPalmMarkedJointRegularization a ((s:ℝ)+v).toNNReal)).re
        rw [Real.toNNReal_add (r:=(s:ℝ)) (p:=v) s.2 hv.1,Real.toNNReal_coe]
      _=_:=by simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a:=0) (b:=(d:ℝ)) f (s:ℝ)
  rw [hE]
  unfold actualPalmMarkedSupIntegrated
  simp only [zero_add,NNReal.coe_add]
  change (∫v in 0..(s:ℝ),f v)+(∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),f v)=∫v in 0..((s:ℝ)+(d:ℝ)),f v
  exact intervalIntegral.integral_add_adjacent_intervals (hI 0 s s.2) (hI (s:ℝ) ((s:ℝ)+(d:ℝ)) (le_add_of_nonneg_right d.2))

def actualPalmMarkedEnvMartingale (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  (F.1 (actualPalmMarkedJointRegularization a t)).re-(F.1 (actualPalmMarkedJointRegularization a 0)).re-
    actualPalmMarkedAdaptedSupIntegral G t a

theorem actualPalmMarkedEnvMartingaleAdapted (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedEnvMartingale ρ p V g t):=by
  letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  have hf:∀s:NNReal,s≤t→Measurable (fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a s)).re):=
    fun s hs=>Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable F).comp (actualPalmMarkedNaturalPastEvaluation t s hs))
  exact ((hf t le_rfl).stronglyMeasurable.sub (hf 0 (zero_le _)).stronglyMeasurable).sub (actualPalmMarkedAdaptedSupIntegralMeasurable G t)

theorem actualPalmMarkedEnvMartingaleIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (actualPalmMarkedEnvMartingale ρ p V g t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have H:=actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  have H':actualPalmMarkedAdaptedSupIntegral (actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)) t
      =ᶠ[ae μ] actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)) 0 t:=by
    filter_upwards [H] with a ha
    exact ha t
  exact ((actualPalmMarkedRegularizedSupRealIntegrable μ _ _).sub (actualPalmMarkedRegularizedSupRealIntegrable μ _ _)).sub
      ((actualPalmMarkedSupIntegratedIntegrable μ _ _ _).congr H'.symm)

theorem actualPalmMarkedEnvMartingaleIncrementAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀s d:NNReal,
      actualPalmMarkedEnvMartingale ρ p V g (s+d) a-actualPalmMarkedEnvMartingale ρ p V g s a=
      actualPalmMarkedEnvDynkinIncrement ρ p V g s d a:=by
  filter_upwards [actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a ha
  intro s d
  unfold actualPalmMarkedEnvMartingale actualPalmMarkedEnvDynkinIncrement
  dsimp only
  rw [ha (s+d),ha s,←actualPalmMarkedSupIntegratedAdd _ s d a]
  ring

theorem actualPalmMarkedEnvCylinderMartingale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedEnvMartingale ρ p V g t))∧
    (∀t,Integrable (actualPalmMarkedEnvMartingale ρ p V g t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp))∧
    ∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
      (∫a in B,actualPalmMarkedEnvMartingale ρ p V g t a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      ∫a in B,actualPalmMarkedEnvMartingale ρ p V g s a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp:=by
  refine ⟨actualPalmMarkedEnvMartingaleAdapted ρ p V g,actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g,?_⟩
  intro s t hst B hB
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let d:=t-s
  have ht:s+d=t:=add_tsub_cancel_of_le hst
  have H:=actualPalmMarkedNaturalPastEnvDynkin ρ hρ hρ1 p hp hpos V g hG s d B hB
  have He':(fun a=>actualPalmMarkedEnvMartingale ρ p V g (s+d) a-actualPalmMarkedEnvMartingale ρ p V g s a)=ᶠ[ae μ]
      actualPalmMarkedEnvDynkinIncrement ρ p V g s d:=by
    filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a ha
    exact ha s d
  have He:=ae_restrict_of_ae (s:=B) He'
  have HI: (∫a in B,actualPalmMarkedEnvMartingale ρ p V g (s+d) a-actualPalmMarkedEnvMartingale ρ p V g s a ∂μ)=0:=
    (integral_congr_ae He).trans H
  have h1:Integrable (actualPalmMarkedEnvMartingale ρ p V g (s+d)) (μ.restrict B):=(actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g _).integrableOn
  have h2:Integrable (actualPalmMarkedEnvMartingale ρ p V g s) (μ.restrict B):=(actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g _).integrableOn
  have Hsub:=integral_sub h1 h2
  exact sub_eq_zero.mp (by simpa only [ht] using Hsub.symm.trans HI)

#print axioms actualPalmMarkedSupIntegratedAdd
#print axioms actualPalmMarkedEnvMartingaleAdapted
#print axioms actualPalmMarkedEnvMartingaleIntegrable
#print axioms actualPalmMarkedEnvMartingaleIncrementAE
#print axioms actualPalmMarkedEnvCylinderMartingale
end
end ASEPTwoPin
