import SteklovLipTraceStrong

noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology ContDiff
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_lip_dilated_graph_lift (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) {s : ℝ} (hs : 0<s) (hs1 : s<1)
    (f g h : Plane→ℝ) (hf : MemLp f 2 (steklovInteriorVolume K))
    (hfc : Continuous f) {L : ℝ≥0} (hL : LipschitzOnWith L f K.carrier)
    (hg : MemLp g 2 (steklovInteriorVolume K)) (hh : MemLp h 2 (steklovInteriorVolume K))
    (hw0 : SteklovWeakPartial (interior K.carrier) f g 0)
    (hw1 : SteklovWeakPartial (interior K.carrier) f h 1) :
    WithLp.toLp 2 (steklovTriple K (steklovDilationOp K hc hs hs1 (hf.toLp f))
      (s • steklovDilationOp K hc hs hs1 (hg.toLp g))
      (s • steklovDilationOp K hc hs hs1 (hh.toLp h)),
      (steklov_trace_cont_memLp K (hfc.comp (steklov_dilation_continuous c s))).toLp (f ∘ steklovDilation c s)) ∈ steklovH1 K := by
  obtain ⟨ε,hε,hMargin⟩:=steklov_dilation_ball_margin K hc hs hs1
  let T:=steklovDilationOp K hc hs hs1
  let F (n : ℕ):=steklovLocalMollify K ε hε n f
  let G (n : ℕ):=steklovLocalMollify K ε hε n g
  let H (n : ℕ):=steklovLocalMollify K ε hε n h
  have hF n:=steklov_local_mollify_smooth K ε hε n hf
  have hG n:=steklov_local_mollify_smooth K ε hε n hg
  have hH n:=steklov_local_mollify_smooth K ε hε n hh
  have hcF n : ContDiff ℝ 1 (F n ∘ steklovDilation c s) :=
    ((hF n).of_le (by norm_num)).comp (by unfold steklovDilation;fun_prop)
  have hball (n : ℕ) {z : Plane} (hz : z∈K.carrier) :
      closedBall (steklovDilation c s z) (steklovMollRadius ε n) ⊆ interior K.carrier :=
    (closedBall_subset_closedBall (steklov_moll_radius_le hε n)).trans (hMargin z hz)
  have h0 (n : ℕ) {z : Plane} (hz : z∈K.carrier) :
      steklovPartial 0 (F n ∘ steklovDilation c s) z=s*(G n (steklovDilation c s z)) := by
    rw [steklov_dilation_partial ((hF n).of_le (by norm_num))]
    exact congrArg (s*·) (steklov_local_mollify_derivative isOpen_interior hf hg 0 hw0 _ _ (hball n hz))
  have h1 (n : ℕ) {z : Plane} (hz : z∈K.carrier) :
      steklovPartial 1 (F n ∘ steklovDilation c s) z=s*(H n (steklovDilation c s z)) := by
    rw [steklov_dilation_partial ((hF n).of_le (by norm_num))]
    exact congrArg (s*·) (steklov_local_mollify_derivative isOpen_interior hf hh 1 hw1 _ _ (hball n hz))
  let X (n : ℕ):=(steklov_bulk_cont_memLp K (hF n).continuous).toLp (F n)
  let Y (n : ℕ):=(steklov_bulk_cont_memLp K (hG n).continuous).toLp (G n)
  let Z (n : ℕ):=(steklov_bulk_cont_memLp K (hH n).continuous).toLp (H n)
  have htF : Tendsto X atTop (𝓝 (hf.toLp f)) := steklov_local_mollify_strong K ε hε hf
  have htG : Tendsto Y atTop (𝓝 (hg.toLp g)) := steklov_local_mollify_strong K ε hε hg
  have htH : Tendsto Z atTop (𝓝 (hh.toLp h)) := steklov_local_mollify_strong K ε hε hh
  have hTri := steklov_triple_tendsto K (T.continuous.continuousAt.tendsto.comp htF)
    ((T.continuous.continuousAt.tendsto.comp htG).const_smul s)
    ((T.continuous.continuousAt.tendsto.comp htH).const_smul s)
  have hTr:=steklov_trace_local_mollify_strong K c s ε hε hMargin hfc hL
  have hFull := (WithLp.prodContinuousLinearEquiv 2 ℝ (SteklovPhysicalL2 K) (SteklovTraceL2 K)).symm.continuous.continuousAt.tendsto.comp (hTri.prodMk_nhds hTr)
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hFull
  apply Eventually.of_forall
  intro n
  have hu : steklovSmoothJet K (F n ∘ steklovDilation c s) (hcF n) ∈ steklovH1 K :=
    Submodule.le_topologicalClosure _ ⟨_,hcF n,rfl⟩
  have hPhys : steklovPhysicalMap K (steklovSmoothJet K (F n ∘ steklovDilation c s) (hcF n))=
    steklovTriple K (T (X n)) (s • T (Y n)) (s • T (Z n)) := by
    have ha (p : Plane→ℝ) (hp : Continuous p) :
      T ((steklov_bulk_cont_memLp K hp).toLp p)=
        (steklov_bulk_cont_memLp K (hp.comp (steklov_dilation_continuous c s))).toLp (p ∘ steklovDilation c s) :=
      steklov_dilation_op_actual K hc hs hs1 _
    unfold X Y Z
    rw [ha (F n) (hF n).continuous,ha (G n) (hG n).continuous,ha (H n) (hH n).continuous]
    have hd0 : (steklov_bulk_cont_memLp K (steklov_partial_cont (hcF n) 0)).toLp
        (steklovPartial 0 (F n ∘ steklovDilation c s)) =
        s • ((steklov_bulk_cont_memLp K ((hG n).continuous.comp
          (steklov_dilation_continuous c s))).toLp (G n ∘ steklovDilation c s)) := by
      rw [←MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      filter_upwards [ae_restrict_mem (μ:=volume) isOpen_interior.measurableSet] with z hz
      exact h0 n (interior_subset hz)
    have hd1 : (steklov_bulk_cont_memLp K (steklov_partial_cont (hcF n) 1)).toLp
        (steklovPartial 1 (F n ∘ steklovDilation c s)) =
        s • ((steklov_bulk_cont_memLp K ((hH n).continuous.comp
          (steklov_dilation_continuous c s))).toLp (H n ∘ steklovDilation c s)) := by
      rw [←MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      filter_upwards [ae_restrict_mem (μ:=volume) isOpen_interior.measurableSet] with z hz
      exact h1 n (interior_subset hz)
    change steklovTriple K ((steklov_bulk_cont_memLp K (hcF n).continuous).toLp _) _ _ = _
    rw [hd0,hd1]
  change WithLp.toLp 2 (steklovTriple K (T (X n)) (s • T (Y n)) (s • T (Z n)),
    (steklov_trace_cont_memLp K (hcF n).continuous).toLp (F n ∘ steklovDilation c s)) ∈ steklovH1 K
  rw [←hPhys]
  exact hu

theorem steklov_lip_weak_graph_lift (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier)
    (f g h : Plane→ℝ) (hf : MemLp f 2 (steklovInteriorVolume K))
    (hfc : Continuous f) {L : ℝ≥0} (hL : LipschitzOnWith L f K.carrier)
    (hg : MemLp g 2 (steklovInteriorVolume K)) (hh : MemLp h 2 (steklovInteriorVolume K))
    (hw0 : SteklovWeakPartial (interior K.carrier) f g 0)
    (hw1 : SteklovWeakPartial (interior K.carrier) f h 1) :
    WithLp.toLp 2 (steklovTriple K (hf.toLp f) (hg.toLp g) (hh.toLp h),
      (steklov_trace_cont_memLp K hfc).toLp f) ∈ steklovH1 K := by
  have hF:=steklov_dilation_allL2_strong K hc (hf.toLp f)
  have hG:=steklov_dilation_allL2_strong K hc (hg.toLp g)
  have hH:=steklov_dilation_allL2_strong K hc (hh.toLp h)
  have hG' := steklov_scale_tendsto.smul hG
  have hH' := steklov_scale_tendsto.smul hH
  simp only [one_smul] at hG' hH'
  have hTri:=steklov_triple_tendsto K hF hG' hH'
  have hTr:=steklov_trace_dilation_strong K hc hfc hL
  have hFull := (WithLp.prodContinuousLinearEquiv 2 ℝ (SteklovPhysicalL2 K) (SteklovTraceL2 K)).symm.continuous.continuousAt.tendsto.comp (hTri.prodMk_nhds hTr)
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hFull
  exact Eventually.of_forall (fun n=>steklov_lip_dilated_graph_lift K hc (steklov_scale_pos n)
    (steklov_scale_lt_one n) f g h hf hfc hL hg hh hw0 hw1)
#print axioms steklov_lip_dilated_graph_lift
#print axioms steklov_lip_weak_graph_lift
end SharpSteklov
