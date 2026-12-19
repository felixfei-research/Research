import MZUnrestrictedDatumDyson

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem datumObserved_derivative_graph
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hPL : (datumObservedOperator L J).IsClosable)
    (w : ℝ→H) (h : ℝ→E) (W : ℝ→H) (t : ℝ) {T : ℝ} (ht : t∈Ioo 0 T)
    (hw : HasDerivAt W (w t) t) (hh : HasDerivAt (MZRaw.prim h) (h t) t)
    (hG : ∀ s∈Icc 0 T, (W s,MZRaw.prim h s)∈(datumObservedOperator L J).graph) :
    (w t,h t)∈(datumObservedOperator L J).closure.graph := by
  let G := (datumObservedOperator L J).graph
  let X := fun s => (W s,MZRaw.prim h s)
  have hD : HasDerivAt X (w t,h t) t := hw.prodMk hh
  rw [hasDerivAt_iff_tendsto_slope] at hD
  have hM : ∀ᶠ s in 𝓝[≠] t, slope X t s ∈ (datumObservedOperator L J).closure.graph := by
    have hloc : Ioo 0 T ∈ 𝓝[≠] t := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
    filter_upwards [hloc] with s hs
    rw [← hPL.graph_closure_eq_closure_graph]
    apply (Submodule.le_topologicalClosure _)
    have hs' := hG s (Ioo_subset_Icc_self hs)
    have ht' := hG t (Ioo_subset_Icc_self ht)
    change (s-t)⁻¹ • (X s-X t) ∈ G
    exact (G.restrictScalars ℝ).smul_mem _ ((G.restrictScalars ℝ).sub_mem hs' ht')
  exact hPL.closure_isClosed.mem_of_tendsto hD hM

set_option maxHeartbeats 1200000 in
theorem datum_turn_integrated_graph_into_dyson
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hgen : MZRawDyson.GeneratedBy L U)
    (T : ℝ) (hT : 0<T) (g : H) (hg : J.toContinuousLinearMap.adjoint g=0)
    (h : ℝ→E) (hh : LocallyIntegrable h volume)
    (W : ℝ→H) (hW : Continuous W) (hWO : ∀ t,J.toContinuousLinearMap.adjoint (W t)=0)
    (hWG : ∀ t∈Icc 0 T, InGeneratorGraph U (MZRaw.prim W t) (W t-t • g+J (MZRaw.prim (MZRaw.prim h) t))) :
    Nonempty (DatumDysonMotion L J U T g h) := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let wc := fun t => U t g-MZRawDyson.forcingU U (fun s=>j (h s)) t
  let cl := MZRawDyson.cutTime T
  let w := wc ∘ cl
  let V := MZRaw.prim w
  have hhI : IntegrableOn h (Ioc 0 T) := (hh.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcI : IntegrableOn (fun s=>j (h s)) (Ioc 0 T) := j.integrable_comp hhI
  have hwcc : ContinuousOn wc (Icc 0 T) := (hU.1 g |>.mono (fun t ht=>ht.1)).sub
    (observed_forcing_continuous_on U hU hc T hT.le _ hcI)
  have hwc : Continuous w := hwcc.comp_continuous (observed_cutTime_continuous T)
    (observed_cutTime_mem T hT.le)
  have hsame (t) (ht : t∈Icc 0 T) : w t=wc t := by simp [w,cl,observed_cutTime_eq T t ht]
  have hG (t) (ht : t∈Icc 0 T) :
      (V t,w t-g+j (MZRaw.prim h t))∈L.graph := by
    have hz := MZRawDyson.dyson_integrated_graph L hL U hU hgen hT (C:=1) (by norm_num)
      (fun s hs v=>by simpa using hc s hs.1 v) g w _ hcI hsame t ht
    change (V t,w t-g+MZRaw.prim (fun s=>j (h s)) t)∈L.graph at hz
    rwa [feedback_primitive_CLM j _ hh] at hz
  have hVc : Continuous V := locallyIntegrable_continuous_primitive _ hwc.locallyIntegrable
  have hVG (t) (ht : t∈Icc 0 T) :
      InGeneratorGraph U (MZRaw.prim V t) (V t-t • g+j (MZRaw.prim (MZRaw.prim h) t)) := by
    let Y := fun s=>w s-g
    let Z := fun s=>j (MZRaw.prim h s)
    have hY : Continuous Y := hwc.sub continuous_const
    have hP := locallyIntegrable_continuous_primitive _ hh
    have hZ : Continuous Z := j.continuous.comp hP
    have hGraph := generatorGraph_primitive_on_horizon U hU.1 hc hU.2.2 hU.2.1 V (Y+Z)
      hVc (hY.add hZ) t ht.1 (fun s hs=>(hgen _ _).mp (hG s ⟨hs.1,hs.2.trans ht.2⟩))
    have he : MZRaw.prim (Y+Z) t=V t-t • g+j (MZRaw.prim (MZRaw.prim h) t) := by
      rw [feedback_primitive_add_loc _ _ hY.locallyIntegrable hZ.locallyIntegrable]
      rw [feedback_primitive_CLM j _ hP.locallyIntegrable]
      change MZRaw.prim (w-(fun _=>g)) t+_ = _
      rw [feedback_primitive_sub_loc _ _ hwc.locallyIntegrable continuous_const.locallyIntegrable]
      simp [V,MZRaw.prim,intervalIntegral.integral_const]
    change InGeneratorGraph U (MZRaw.prim V t) (MZRaw.prim (Y+Z) t) at hGraph
    rwa [he] at hGraph
  have heq (t) (ht : t∈Icc 0 T) : W t=V t := by
    let X := W-V
    have hX : Continuous X := hW.sub hVc
    have hGX (s) (hs : s∈Icc 0 T) : InGeneratorGraph U (MZRaw.prim X s) (X s-s • (0:H)) := by
      have hz := generatorGraph_sub_smul U (hWG s hs) (hVG s hs) (1:ℝ)
      rw [one_smul,one_smul,← feedback_primitive_sub_loc W V hW.locallyIntegrable hVc.locallyIntegrable] at hz
      rw [smul_zero,sub_zero]
      have hEq : W s-s • g+j (MZRaw.prim (MZRaw.prim h) s) -
          (V s-s • g+j (MZRaw.prim (MZRaw.prim h) s)) = X s := by
        change _ = W s-V s
        abel
      change InGeneratorGraph U (MZRaw.prim X s)
        (W s-s • g+j (MZRaw.prim (MZRaw.prim h) s) -
          (V s-s • g+j (MZRaw.prim (MZRaw.prim h) s))) at hz
      rwa [hEq] at hz
    have he := observed_primitive_Cauchy_unique U hU.1 hc hU.2.2 hU.2.1
      (0:H) X hX T hT hGX t ht
    have hz : feedbackOrbit U (0:H)=0 := funext fun s => (U (max s 0)).map_zero
    rw [hz] at he
    have he0 : X t=0 := he.trans intervalIntegral.integral_zero
    exact sub_eq_zero.mp he0
  have ha (t) (ht : t∈Ioo 0 T) : HasDerivAt W (w t) t := by
    have hI : IntervalIntegrable w volume 0 t := hwc.intervalIntegrable 0 t
    have hhV : HasDerivAt V (w t) t :=
      intervalIntegral.integral_hasDerivAt_right hI
        (hwc.stronglyMeasurable.stronglyMeasurableAtFilter) hwc.continuousAt
    apply hhV.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact heq s (Ioo_subset_Icc_self hs)
  have hPg (t) (ht : t∈Ioo 0 T) : p (w t)=0 := by
    let pR : H→L[ℝ] E := p.restrictScalars ℝ
    have hd := (pR.hasFDerivAt.comp_hasDerivAt t (ha t ht))
    have he : (pR ∘ W) = fun _=> (0:E) := funext hWO
    rw [he] at hd
    have hE := hd.deriv.symm.trans ((hasDerivAt_const t (0:E)).deriv)
    exact hE
  have hraw (t) (ht : t∈Ioo 0 T) : (W t,MZRaw.prim h t) ∈ (datumObservedOperator L J).graph := by
    have hz := datumObserved_graph_of_generator L J (hG t (Ioo_subset_Icc_self ht))
    rw [← heq t (Ioo_subset_Icc_self ht)] at hz
    change (W t,p (w t-g+j (MZRaw.prim h t))) ∈ _ at hz
    have hj : p (j (MZRaw.prim h t))=MZRaw.prim h t := feedback_adjoint_isometry_left J _
    rw [map_add,map_sub,hPg t ht,hg,sub_zero,zero_add,hj] at hz
    exact hz
  refine ⟨⟨w,hwc.continuousOn,hhI,?_,hsame⟩⟩
  have hne : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) T), x≠T := by
    exact (show ∀ᵐ x ∂volume, x≠T by simp [ae_iff]).filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [(feedback_primitive_derivative_ae h hh).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) T) measurableSet_Ioc,hne] with t hdt ht hn
  have ht' : t∈Ioo (0:ℝ) T := ⟨ht.1,lt_of_le_of_ne ht.2 hn⟩
  -- Interior membership alone supplies all difference quotients in a neighborhood.
  have hhG : ∀ s∈Ioo 0 T, (W s,MZRaw.prim h s)∈(datumObservedOperator L J).closure.graph :=
    fun s hs => by
      rw [← hPL.graph_closure_eq_closure_graph]
      exact (Submodule.le_topologicalClosure _) (hraw s hs)
  let X := fun s=>(W s,MZRaw.prim h s)
  have hd : HasDerivAt X (w t,h t) t := (ha t ht').prodMk hdt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  apply hPL.closure_isClosed.mem_of_tendsto hd
  have hloc : Ioo 0 T ∈ 𝓝[≠] t := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2)
  filter_upwards [hloc] with s hs
  change (s-t)⁻¹ • (X s-X t) ∈ (datumObservedOperator L J).closure.graph
  exact ((datumObservedOperator L J).closure.graph.restrictScalars ℝ).smul_mem _
    (((datumObservedOperator L J).closure.graph.restrictScalars ℝ).sub_mem (hhG s hs) (hhG t ht'))

#print axioms datum_turn_integrated_graph_into_dyson
end MZFeedbackUnrestricted
