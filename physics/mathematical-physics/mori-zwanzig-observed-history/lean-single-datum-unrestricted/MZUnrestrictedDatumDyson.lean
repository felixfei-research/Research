import MZUnrestrictedDatumDifferentiation
import MZObservedDuhamelContinuityDraft

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def datumObservedOperator (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H) : H →ₗ.[ℂ] E :=
  LinearMap.compPMap J.toContinuousLinearMap.adjoint.toLinearMap L

structure DatumDysonMotion (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (U : ℝ → H →L[ℂ] H) (T : ℝ) (g : H) (h : ℝ→E) where
  w : ℝ→H
  continuous_w : ContinuousOn w (Icc 0 T)
  integrable_h : IntegrableOn h (Ioc 0 T)
  graph_output : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (w t,h t) ∈
    (datumObservedOperator L J).closure.graph
  equation : ∀ t∈Icc 0 T, w t = U t g-MZRawDyson.forcingU U (fun s=>J (h s)) t

theorem datumObserved_graph_of_generator
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H) {x y : H} (h : (x,y) ∈ L.graph) :
    (x,J.toContinuousLinearMap.adjoint y) ∈ (datumObservedOperator L J).graph := by
  obtain ⟨u,hu,huy⟩ := L.mem_graph_iff.mp h
  exact (datumObservedOperator L J).mem_graph_iff.mpr
    ⟨⟨u.1,u.2⟩,hu,congrArg J.toContinuousLinearMap.adjoint huy⟩

theorem datumObserved_integrate_closed
    (L : H →ₗ.[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hPL : (datumObservedOperator L J).IsClosable)
    (x : ℝ→H) (y : ℝ→E) (t : ℝ) (ht : 0≤t)
    (hx : IntegrableOn x (Ioc 0 t)) (hy : IntegrableOn y (Ioc 0 t))
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 t), (x s,y s) ∈ (datumObservedOperator L J).closure.graph) :
    (MZRaw.prim x t,MZRaw.prim y t) ∈ (datumObservedOperator L J).closure.graph := by
  let G := (datumObservedOperator L J).closure.graph
  by_cases hz : t=0
  · subst t
    simp only [MZRaw.prim,intervalIntegral.integral_same]
    exact G.zero_mem
  have ht₀ := lt_of_le_of_ne ht (Ne.symm hz)
  have hxy := hx.prodMk hy
  have hvol : volume (Ioc (0:ℝ) t)=ENNReal.ofReal t := by simp
  have h' := (G.restrictScalars ℝ).convex.set_average_mem hPL.closure_isClosed
    (by rwa [hvol,ENNReal.ofReal_ne_zero_iff]) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    h hxy
  rw [setAverage_eq] at h'
  have hr : volume.real (Ioc (0:ℝ) t)=t := by
    change (volume (Ioc (0:ℝ) t)).toReal=t
    rw [hvol,ENNReal.toReal_ofReal ht]
  rw [hr] at h'
  have h'' := (G.restrictScalars ℝ).smul_mem t h'
  rw [smul_smul,mul_inv_cancel₀ hz,one_smul] at h''
  unfold MZRaw.prim
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  have he : (∫ s in Ioc 0 t,(x s,y s)) = ((∫ s in Ioc 0 t,x s),(∫ s in Ioc 0 t,y s)) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℂ H E).integral_comp_comm hxy).symm
    · exact ((ContinuousLinearMap.snd ℂ H E).integral_comp_comm hxy).symm
  rwa [← he]

set_option maxHeartbeats 1000000 in
theorem DatumDysonMotion.integrated_hidden
    {L : H →ₗ.[ℂ] H} {J : E →ₗᵢ[ℂ] H} {U : ℝ → H →L[ℂ] H}
    {T : ℝ} {g : H} {h : ℝ→E}
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hgen : MZRawDyson.GeneratedBy L U)
    (hT : 0<T) (hg : J.toContinuousLinearMap.adjoint g=0)
    (M : DatumDysonMotion L J U T g h) (hhl : LocallyIntegrable h volume) :
    ∃ W : ℝ→H, Continuous W ∧ W 0=0 ∧ (∀ t,J.toContinuousLinearMap.adjoint (W t)=0) ∧
      (∀ t∈Icc 0 T, InGeneratorGraph U (MZRaw.prim W t) (W t-t • g+J (MZRaw.prim (MZRaw.prim h) t))) := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let cl := MZRawDyson.cutTime T
  let w := fun t=>M.w (cl t)
  have hwc : Continuous w := M.continuous_w.comp_continuous (observed_cutTime_continuous T)
    (observed_cutTime_mem T hT.le)
  have hsame (t) (ht : t∈Icc 0 T) : w t=M.w t := by simp [w,cl,observed_cutTime_eq T t ht]
  have hi : IntegrableOn (fun s=>j (h s)) (Ioc 0 T) := j.integrable_comp M.integrable_h
  have heq (t) (ht : t∈Icc 0 T) : w t=U t g-MZRawDyson.forcingU U (fun s=>j (h s)) t :=
    (hsame t ht).trans (M.equation t ht)
  have hG (t) (ht : t∈Icc 0 T) :
      (MZRaw.prim w t,w t-g+j (MZRaw.prim h t))∈L.graph := by
    have hraw := MZRawDyson.dyson_integrated_graph L hL U hU hgen hT (C:=1) (by norm_num)
      (fun s hs v=>by simpa using hc s hs.1 v) g w _ hi heq t ht
    change (MZRaw.prim w t,w t-g+MZRaw.prim (fun s=>j (h s)) t)∈L.graph at hraw
    have hInt : IntervalIntegrable h volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (M.integrable_h.mono_set (Ioc_subset_Ioc_right ht.2))
    have he : MZRaw.prim (fun s => j (h s)) t=j (MZRaw.prim h t) := by
      unfold MZRaw.prim
      rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
      exact j.integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hInt)
    rwa [he] at hraw
  have hO (t) (ht : t∈Icc 0 T) : p (w t)=0 := by
    have hs : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hObs := datumObserved_graph_of_generator L J (hG t ht)
    have hObsC : (MZRaw.prim w t,p (w t-g+j (MZRaw.prim h t))) ∈
        (datumObservedOperator L J).closure.graph := by
      rw [← hPL.graph_closure_eq_closure_graph]
      exact (Submodule.le_topologicalClosure _) hObs
    have hE : (MZRaw.prim w t,MZRaw.prim h t)∈(datumObservedOperator L J).closure.graph := by
      apply datumObserved_integrate_closed L J hPL w h t ht.1
        (hwc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (M.integrable_h.mono_set hs)
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) M.graph_output,
        ae_restrict_mem (μ:=volume) (s:=Ioc 0 t) measurableSet_Ioc] with s hG' hst
      rw [hsame s ⟨hst.1.le,hst.2.trans ht.2⟩]
      exact hG'
    have hY : p (w t-g+j (MZRaw.prim h t))=MZRaw.prim h t := by
      let F := (datumObservedOperator L J).closure
      obtain ⟨u,hu,hy⟩ := F.mem_graph_iff.mp hObsC
      obtain ⟨v,hv,hz⟩ := F.mem_graph_iff.mp hE
      have e : u=v := Subtype.ext (hu.trans hv.symm)
      exact hy.symm.trans (e ▸ hz)
    have hPJ : p (j (MZRaw.prim h t))=MZRaw.prim h t := by
      exact feedback_adjoint_isometry_left J _
    rw [map_add,map_sub,hg,sub_zero,hPJ] at hY
    exact add_right_cancel (by simpa only [zero_add] using hY : p (w t)+MZRaw.prim h t=0+MZRaw.prim h t)
  have hOall (t : ℝ) : p (w t)=0 := by
    have hc' := observed_cutTime_mem T hT.le t
    change p (M.w (cl t))=0
    rw [← hsame (cl t) hc']
    exact hO _ hc'
  let W := MZRaw.prim w
  have hW : Continuous W := locallyIntegrable_continuous_primitive _ hwc.locallyIntegrable
  have hk : ∀ t, p (W t)=0 := by
    intro t
    change p (MZRaw.prim w t)=0
    rw [← feedback_primitive_CLM p _ hwc.locallyIntegrable,show (fun t=>p (w t))=0 from funext hOall]
    exact intervalIntegral.integral_zero
  refine ⟨W,hW,by simp [W,MZRaw.prim],hk,?_⟩
  intro t ht
  let V := fun s=>w s-g+j (MZRaw.prim h s)
  have hV : Continuous V := (hwc.sub continuous_const).add
    (j.continuous.comp (locallyIntegrable_continuous_primitive _ hhl))
  have hgc := generatorGraph_primitive_on_horizon U hU.1 hc hU.2.2 hU.2.1 W
    V hW hV t ht.1 (fun s hs=>(hgen _ _).mp (hG s ⟨hs.1,hs.2.trans ht.2⟩))
  have hY : MZRaw.prim V t=W t-t • g+j (MZRaw.prim (MZRaw.prim h) t) := by
    let Y := fun s=>w s-g
    let Z := fun s=>j (MZRaw.prim h s)
    have hY : Continuous Y := hwc.sub continuous_const
    have hZ : Continuous Z := j.continuous.comp (locallyIntegrable_continuous_primitive _ hhl)
    change MZRaw.prim (Y+Z) t=_
    rw [feedback_primitive_add_loc _ _ hY.locallyIntegrable hZ.locallyIntegrable]
    rw [feedback_primitive_CLM j _ (locallyIntegrable_continuous_primitive _ hhl).locallyIntegrable]
    change MZRaw.prim (w-(fun _=>g)) t+_ = _
    rw [feedback_primitive_sub_loc _ _ hwc.locallyIntegrable continuous_const.locallyIntegrable]
    simp [W,MZRaw.prim,intervalIntegral.integral_const]
  change InGeneratorGraph U (MZRaw.prim W t) (MZRaw.prim V t) at hgc
  rw [hY] at hgc
  exact hgc

#print axioms DatumDysonMotion.integrated_hidden
end MZFeedbackUnrestricted
