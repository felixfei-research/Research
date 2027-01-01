import RobinLocalMollifyStrong
import RobinDilationAllL2

noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 3000000
variable {dim : ℕ}

theorem dilation_partial {f : Point dim → ℝ} (hf : ContDiff ℝ 1 f)
    (c : Point dim) (s : ℝ) (i : Fin dim) (z : Point dim) :
    bulkPartial i (f ∘ dilation c s) z = s * bulkPartial i f (dilation c s z) := by
  have hd : HasFDerivAt (dilation c s) (s • ContinuousLinearMap.id ℝ (Point dim)) z := by
    unfold dilation
    simpa using (((hasFDerivAt_id (𝕜:=ℝ) z).sub_const c).const_smul s).const_add c
  have H := ((hf.differentiable (by norm_num) (dilation c s z)).hasFDerivAt.comp z hd).fderiv
  unfold bulkPartial
  rw [H]
  simp

def graphTuple (K : Region dim) (f : BulkL2 K.carrier) (g : Fin dim → BulkL2 K.carrier) :
    BulkGraph K.carrier := WithLp.toLp 2 (f,WithLp.toLp 2 g)

theorem graphTuple_tendsto (K : Region dim) {f : ℕ → BulkL2 K.carrier}
    {g : ℕ → Fin dim → BulkL2 K.carrier} {F : BulkL2 K.carrier} {G : Fin dim → BulkL2 K.carrier}
    (hf : Tendsto f atTop (𝓝 F)) (hg : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (G i))) :
    Tendsto (fun n => graphTuple K (f n) (g n)) atTop (𝓝 (graphTuple K F G)) := by
  have H : Tendsto g atTop (𝓝 G) := tendsto_pi_nhds.mpr hg
  have H₁ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim => BulkL2 K.carrier)).symm.continuous.continuousAt.tendsto.comp H
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (BulkL2 K.carrier) (GradientL2 K.carrier)).symm.continuous.continuousAt.tendsto.comp (hf.prodMk_nhds H₁)

theorem weak_dilated_lift (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) {s : ℝ} (hs : 0<s) (hs1 : s<1)
    (f : Point dim → ℝ) (g : Fin dim → Point dim → ℝ)
    (hf : MemLp f 2 (BulkMeasure K.carrier))
    (hg : ∀ i, MemLp (g i) 2 (BulkMeasure K.carrier))
    (hw : ∀ i, RobinWeakPartial dim K.carrier f (g i) i) :
    graphTuple K (dilationOp K hc hs hs1 (hf.toLp f))
      (fun i => s • dilationOp K hc hs hs1 ((hg i).toLp (g i))) ∈ H1 K := by
  obtain ⟨ε,hε,hMargin⟩ := dilation_ball_margin K hc hs hs1
  let T := dilationOp K hc hs hs1
  let F (n : ℕ) := robinLocalMollify K ε hε n f
  let G (i : Fin dim) (n : ℕ) := robinLocalMollify K ε hε n (g i)
  have hF n := robin_local_mollify_smooth K ε hε n hf
  have hG i n := robin_local_mollify_smooth K ε hε n (hg i)
  have hcF n : ContDiff ℝ 1 (F n ∘ dilation c s) :=
    ((hF n).of_le (by norm_num)).comp (by unfold dilation; fun_prop)
  have hball (n : ℕ) {z : Point dim} (hz : z∈closure K.carrier) :
      closedBall (dilation c s z) (robinMollRadius ε n) ⊆ K.carrier :=
    (closedBall_subset_closedBall (robin_moll_radius_le hε n)).trans (hMargin z hz)
  have hi (i : Fin dim) (n : ℕ) {z : Point dim} (hz : z∈closure K.carrier) :
      bulkPartial i (F n ∘ dilation c s) z = s*(G i n (dilation c s z)) := by
    rw [dilation_partial ((hF n).of_le (by norm_num))]
    exact congrArg (s*·) (robin_local_mollify_derivative dim K.open_carrier hf (hg i) i (hw i) _ _ (hball n hz))
  let X (n : ℕ) := (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (hF n).continuous).toLp (F n)
  let Y (i : Fin dim) (n : ℕ) := (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (hG i n).continuous).toLp (G i n)
  have htF : Tendsto X atTop (𝓝 (hf.toLp f)) := robin_local_mollify_strong K ε hε hf
  have htG (i : Fin dim) : Tendsto (Y i) atTop (𝓝 ((hg i).toLp (g i))) := robin_local_mollify_strong K ε hε (hg i)
  have hTri := graphTuple_tendsto K (T.continuous.continuousAt.tendsto.comp htF)
    (fun i => ((T.continuous.continuousAt.tendsto.comp (htG i)).const_smul s))
  apply (Submodule.isClosed_topologicalClosure (smoothCore K)).mem_of_tendsto hTri
  apply Eventually.of_forall
  intro n
  apply Submodule.le_topologicalClosure
  change ∃ p : Point dim → ℝ, ∃ hp : ContDiff ℝ 1 p, _ = regionJet K p hp
  refine ⟨F n ∘ dilation c s,hcF n,?_⟩
  have ha (p : Point dim → ℝ) (hp : Continuous p) :
      T ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hp).toLp p)=
      (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (hp.comp (dilation_continuous c s))).toLp (p ∘ dilation c s) :=
    dilation_op_actual K hc hs hs1 _
  symm
  apply bulkGraph_ext
  · rw [regionJet_mass]
    change _ = T (X n)
    exact (ha (F n) (hF n).continuous).symm
  · intro i
    rw [regionJet_partial]
    change _ = s • T (Y i n)
    rw [show T (Y i n) = _ from ha (G i n) (hG i n).continuous,←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem (μ:=volume) K.open_carrier.measurableSet] with z hz
    exact hi i n (subset_closure hz)

#print axioms weak_dilated_lift
end RobinFull
