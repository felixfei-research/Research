import SteklovLocalMollifyStrong

noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology ContDiff
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_dilation_ball_margin (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ∃ ε : ℝ,0<ε ∧∀ z∈K.carrier,closedBall (steklovDilation c s z) ε⊆interior K.carrier := by
  have hK := K.compact.image (steklov_dilation_continuous c s)
  obtain ⟨ε,hε,H⟩:=hK.exists_cthickening_subset_open isOpen_interior (steklov_dilation_inward K hc hs.le hs1)
  exact ⟨ε,hε,fun z hz=>(closedBall_subset_cthickening (mem_image_of_mem _ hz) ε).trans H⟩

theorem steklov_dilation_partial {f : Plane→ℝ} (hf : ContDiff ℝ 1 f) (c : Plane) (s : ℝ)
    (i : Fin 2) (z : Plane) :
    steklovPartial i (f ∘ steklovDilation c s) z=s*steklovPartial i f (steklovDilation c s z) := by
  have hd : HasFDerivAt (steklovDilation c s) (s • ContinuousLinearMap.id ℝ Plane) z := by
    unfold steklovDilation
    simpa using (((hasFDerivAt_id (𝕜:=ℝ) z).sub_const c).const_smul s).const_add c
  have H := ((hf.differentiable (by norm_num) (steklovDilation c s z)).hasFDerivAt.comp z hd).fderiv
  unfold steklovPartial
  rw [H]
  simp

def steklovTriple (K : DiameterAlignedBody) (f g h : SteklovBulkL2 K) : SteklovPhysicalL2 K :=
  WithLp.toLp 2 (f,WithLp.toLp 2 (g,h))

theorem steklov_triple_tendsto (K : DiameterAlignedBody)
    {f g h : ℕ→SteklovBulkL2 K} {F G H : SteklovBulkL2 K}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) (hh : Tendsto h atTop (𝓝 H)) :
    Tendsto (fun n=>steklovTriple K (f n) (g n) (h n)) atTop (𝓝 (steklovTriple K F G H)) := by
  have H₁:= (WithLp.prodContinuousLinearEquiv 2 ℝ (SteklovBulkL2 K) (SteklovBulkL2 K)).symm.continuous.continuousAt.tendsto.comp (hg.prodMk_nhds hh)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (SteklovBulkL2 K) (SteklovGradL2 K)).symm.continuous.continuousAt.tendsto.comp (hf.prodMk_nhds H₁)

theorem steklov_weak_dilated_lift (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) {s : ℝ} (hs : 0<s) (hs1 : s<1)
    (f g h : Plane→ℝ) (hf : MemLp f 2 (steklovInteriorVolume K))
    (hg : MemLp g 2 (steklovInteriorVolume K)) (hh : MemLp h 2 (steklovInteriorVolume K))
    (hw0 : SteklovWeakPartial (interior K.carrier) f g 0)
    (hw1 : SteklovWeakPartial (interior K.carrier) f h 1) :
    steklovTriple K (steklovDilationOp K hc hs hs1 (hf.toLp f))
      (s • steklovDilationOp K hc hs hs1 (hg.toLp g))
      (s • steklovDilationOp K hc hs hs1 (hh.toLp h)) ∈ range (steklovH1Physical K) := by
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
  apply (steklov_H1_physical_closed K).mem_of_tendsto hTri
  apply Eventually.of_forall
  intro n
  let u : steklovH1 K := ⟨steklovSmoothJet K (F n ∘ steklovDilation c s) (hcF n),
    Submodule.le_topologicalClosure _ ⟨_,hcF n,rfl⟩⟩
  refine ⟨u,?_⟩
  change steklovPhysicalMap K (steklovSmoothJet K (F n ∘ steklovDilation c s) (hcF n))=
    steklovTriple K (T (X n)) (s • T (Y n)) (s • T (Z n))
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

#print axioms steklov_dilation_ball_margin
#print axioms steklov_weak_dilated_lift
end SharpSteklov
