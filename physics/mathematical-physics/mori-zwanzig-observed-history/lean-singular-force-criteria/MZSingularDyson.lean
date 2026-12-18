import MZSingularRawCriterion
import MZSingleDatumDifferentiation
import MZObservedDuhamelContinuityDraft

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]

set_option maxHeartbeats 1500000 in
theorem singular_dyson_iff_force_primitive
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖) (hg : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable)
    (S : ℝ→K→L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L).closure S)
    (T : ℝ) (hT : 0<T) (g : K)
    (h : ℝ→H) (hh : LocallyIntegrable h volume) :
    let B := generatorLaplaceOne U hU.1 hc hU.2.2 hU.2.1
    let w := fun t=>(singularOrbit K S g t:H)
    (∃ M : MZRawDyson.DysonMotion K L U T (g:H), M.h=ᵐ[volume.restrict (Ioc 0 T)] h) ↔
      ∀ t∈Icc 0 T, B (primitive h t)=singularForceCoordinate B w g t := by
  intro B w
  let A := MZYosida.rawCompression K L
  let u := singularOrbit K S g
  have hu := singularOrbit_continuous K S hS g
  have hw : Continuous w := K.subtypeL.continuous.comp hu
  have hud (t : ℝ) : ((primitive u t:K):H)=primitive w t :=
    (feedback_primitive_CLM K.subtypeL u hu.locallyIntegrable t).symm
  have hUF (t : ℝ) (ht : 0≤t) : (primitive u t,u t-g)∈A.closure.graph :=
    singularOrbit_graph K A.closure S hS hsg g t ht
  constructor
  · rintro ⟨M,hMh⟩ t ht
    let v := M.w ∘ MZRawDyson.cutTime T
    have hv : Continuous v := M.continuous_w.comp_continuous (observed_cutTime_continuous T)
      (observed_cutTime_mem T hT.le)
    have hvSame (s) (hs : s∈Icc 0 T) : v s=M.w s := by simp [v,observed_cutTime_eq T s hs]
    have hvP (s) (hs : s∈Icc 0 T) : primitive v s=primitive M.w s := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      exact hvSame r ⟨hr.1,hr.2.trans hs.2⟩
    have raw (s) (hs : s∈Icc 0 T) := MZRawDyson.dyson_to_raw K L hL hPL U hU hg
      hT (C:=1) (by norm_num) (fun t ht x=>by simpa using hc t ht.1 x) g M s hs
    have hE (s) (hs : s∈Icc 0 T) : ∃ y, (primitive v s,y)∈L.graph ∧
        v s=(g:H)+K.starProjection y := by
      obtain ⟨_,x,hx,he⟩ := raw s hs
      exact ⟨L x,L.mem_graph_iff.mpr ⟨x,hx.trans (hvP s hs).symm,rfl⟩,
        (hvSame s hs).trans he⟩
    let y (s : ℝ) := if hs : s∈Icc 0 T then (hE s hs).choose else 0
    have hvK (s) (hs : s∈Icc 0 T) : v s∈K := hvSame s hs ▸ (raw s hs).1
    have hpK (s) (hs : s∈Icc 0 T) : primitive v s∈K := by
      apply K.starProjection_eq_self_iff.mp
      rw [← feedback_primitive_CLM K.starProjection _ hv.locallyIntegrable]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      exact K.starProjection_eq_self_iff.mpr (hvK r ⟨hr.1,hr.2.trans hs.2⟩)
    let N : MZRaw.RawMotion K L.graph T (g:H) := ⟨v,y,hv,hvK,hpK,
      (fun s hs=>by simpa only [y,dif_pos hs] using (hE s hs).choose_spec.1),
      (fun s hs=>by simpa only [y,dif_pos hs] using (hE s hs).choose_spec.2)⟩
    have hMatch := singular_raw_matches_minimal_orbit K L U hc hU.2.1 hg hA S hS hsg T hT g N
    have hMmatch (s) (hs : s∈Icc 0 T) : M.w s=w s :=
      (hvSame s hs).symm.trans (hMatch s hs)
    have hpMatch : primitive M.w t=primitive w t := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hMmatch s ⟨hs.1,hs.2.trans ht.2⟩
    have hHm : primitive M.h t=primitive h t :=
      feedback_primitive_eq_on_horizon ht hMh
    have hG := MZRawDyson.dyson_integrated_graph L hL U hU hg hT (C:=1) (by norm_num)
      (fun t ht x=>by simpa using hc t ht.1 x) (g:H) M.w M.h M.integrable_h M.equation t ht
    change (primitive M.w t,M.w t-(g:H)+primitive M.h t)∈L.graph at hG
    rw [hpMatch,hMmatch t ht,hHm] at hG
    exact (singularForceCoordinate_recovery L U hU.1 hc hU.2.2 hU.2.1 hg w g t _).mpr hG
  · intro hF
    have hgF (t) (ht : t∈Icc 0 T) : (primitive w t,w t-(g:H)+primitive h t)∈L.graph :=
      (singularForceCoordinate_recovery L U hU.1 hc hU.2.2 hU.2.1 hg w g t _).mp (hF t ht)
    have hQF (t) (ht : t∈Icc 0 T) :
        K.starProjection (w t-(g:H)+primitive h t)=w t-(g:H) := by
      let y := w t-(g:H)+primitive h t
      have hG' : (primitive u t,K.orthogonalProjection y)∈A.graph :=
        (singular_rawCompression_graph K L _ _).mpr ⟨y,hud t ▸ (hgF t ht),rfl⟩
      have hC : (primitive u t,K.orthogonalProjection y)∈A.closure.graph := by
        rw [← hA.graph_closure_eq_closure_graph]
        exact (Submodule.le_topologicalClosure _) hG'
      exact congrArg (fun z : K=>(z:H)) (MZRawDyson.graph_is_functional A.closure hC (hUF t ht.1))
    let P := MZRawDyson.observedOperator K L
    have hObs (t) (ht : t∈Icc 0 T) : (primitive w t,primitive h t)∈P.graph := by
      obtain ⟨x,hx,hm⟩ := L.mem_graph_iff.mp (hgF t ht)
      have hE : P ⟨x.1,x.2⟩ = primitive h t := by
        change L x-K.starProjection (L x)=_
        change L x=w t-(g:H)+primitive h t at hm
        rw [hm,hQF t ht]
        abel
      exact P.mem_graph_iff.mpr ⟨⟨x.1,x.2⟩,hx,hE⟩
    have hI : IntegrableOn h (Ioc 0 T) :=
      (hh.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
    let V := fun t=> U t g-MZRawDyson.forcingU U h t
    let v := V ∘ MZRawDyson.cutTime T
    have hVc : ContinuousOn V (Icc 0 T) := ((hU.1 (g:H)).mono (fun s hs=>hs.1)).sub
      (observed_forcing_continuous_on U hU hc T hT.le h hI)
    have hv : Continuous v := hVc.comp_continuous (observed_cutTime_continuous T)
      (observed_cutTime_mem T hT.le)
    have hvEq (t) (ht : t∈Icc 0 T) : v t=V t := by simp [v,observed_cutTime_eq T t ht]
    have hvG (t) (ht : t∈Icc 0 T) : (primitive v t,v t-(g:H)+primitive h t)∈L.graph :=
      MZRawDyson.dyson_integrated_graph L hL U hU hg hT (C:=1) (by norm_num)
        (fun t ht x=>by simpa using hc t ht.1 x) (g:H) v h hI hvEq t ht
    have hLV {x y : H} (he : (x,y)∈L.graph) : (inner ℂ x y).re≤0 :=
      generatorGraph_dissipative U hc hU.2.1 ((hg _ _).mp he)
    have hE : ∀ t∈Icc 0 T, w t=v t := by
      apply singular_integrated_forced_unique (G:=L.graph) (F:=fun t=>(g:H)-primitive h t) hLV T hT w v hw hv
      · intro t ht
        rw [show w t-((g:H)-primitive h t)=w t-(g:H)+primitive h t by abel]
        exact hgF t ht
      · intro t ht
        rw [show v t-((g:H)-primitive h t)=v t-(g:H)+primitive h t by abel]
        exact hvG t ht
    have hlo : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), s≠T :=
      (show ∀ᵐ s ∂volume, s≠T by simp [ae_iff]).filter_mono (ae_mono Measure.restrict_le_self)
    let M : MZRawDyson.DysonMotion K L U T (g:H) := ⟨w,h,hw.continuousOn,hI,?_,fun t ht => (hE t ht).trans (hvEq t ht)⟩
    · refine ⟨M,Filter.EventuallyEq.rfl⟩
    · filter_upwards [(feedback_primitive_derivative_ae h hh).filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) T) measurableSet_Ioc,hlo] with t hdt ht hnt
      have ht' : t∈Ioo (0:ℝ) T := ⟨ht.1,lt_of_le_of_ne ht.2 hnt⟩
      let X := fun s => (primitive w s,primitive h s)
      have hd : HasDerivAt X (w t,h t) t := (MZRaw.prim_der hw t).prodMk hdt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      change (w t,h t) ∈ P.closure.graph
      apply hPL.closure_isClosed.mem_of_tendsto hd
      have hloc : Ioo 0 T∈𝓝[≠] t := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2)
      filter_upwards [hloc] with s hs
      rw [← hPL.graph_closure_eq_closure_graph]
      apply (Submodule.le_topologicalClosure _)
      change (s-t)⁻¹ • (X s-X t)∈P.graph
      exact (P.graph.restrictScalars ℝ).smul_mem _
        ((P.graph.restrictScalars ℝ).sub_mem (hObs s (Ioo_subset_Icc_self hs)) (hObs t (Ioo_subset_Icc_self ht')))

#print axioms singular_dyson_iff_force_primitive
end MZResidue
