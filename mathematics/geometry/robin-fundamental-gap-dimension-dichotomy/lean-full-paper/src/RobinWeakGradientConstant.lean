import RobinZeroGradientConstant
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 1000000
theorem weak_zero_gradient_dilated_constant (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) (f : Point dim→ℝ) (hf : MemLp f 2 (BulkMeasure K.carrier))
    (hw : ∀ i : Fin dim,RobinWeakPartial dim K.carrier f 0 i) :
    dilationOp K hc hs hs1 (hf.toLp f)∈constantSubspace K := by
  obtain ⟨ε,hε,hMargin⟩:=dilation_ball_margin K hc hs hs1
  let F (n : ℕ) := robinLocalMollify K ε hε n f
  have hF n := robin_local_mollify_smooth K ε hε n hf
  have hcF n : ContDiff ℝ 1 (F n ∘ dilation c s) :=
    ((hF n).of_le (by norm_num)).comp (by unfold dilation; fun_prop)
  have hi (n : ℕ) (z : Point dim) (hz : z∈K.carrier) (i : Fin dim) :
      bulkPartial i (F n ∘ dilation c s) z=0 := by
    have hball : closedBall (dilation c s z) (robinMollRadius ε n)⊆K.carrier :=
      (closedBall_subset_closedBall (robin_moll_radius_le hε n)).trans (hMargin z (subset_closure hz))
    rw [dilation_partial ((hF n).of_le (by norm_num))]
    have H := robin_local_mollify_derivative dim K.open_carrier hf (MemLp.zero) i (hw i) (robinMollRadius ε n) (robin_moll_radius_pos hε n) hball
    change bulkPartial i (F n) (dilation c s z)=_ at H
    rw [H]
    have hzero : K.carrier.indicator (0 : Point dim→ℝ)=0 := by funext x; by_cases hx:x∈K.carrier <;> simp [hx]
    rw [hzero]
    simp [robinMollify]
  let X (n : ℕ) := (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (hF n).continuous).toLp (F n)
  have htF : Tendsto X atTop (𝓝 (hf.toLp f)) := robin_local_mollify_strong K ε hε hf
  let T := dilationOp K hc hs hs1
  apply (constant_subspace_closed K).mem_of_tendsto (T.continuous.continuousAt.tendsto.comp htF)
  apply Eventually.of_forall
  intro n
  have H := smooth_zero_gradient_constant K (hcF n) (hi n)
  have he : T (X n)=massMap K.carrier (H1SmoothValue K (F n ∘ dilation c s) (hcF n)).val :=
    dilation_op_actual K hc hs hs1 _
  change T (X n)∈constantSubspace K
  rwa [he]

theorem weak_zero_gradient_constant (K : Region dim) (f : Point dim→ℝ) (hf : MemLp f 2 (BulkMeasure K.carrier))
    (hw : ∀ i : Fin dim,RobinWeakPartial dim K.carrier f 0 i) :
    hf.toLp f∈constantSubspace K := by
  obtain ⟨c,hc⟩:=K.nonempty
  apply (constant_subspace_closed K).mem_of_tendsto (dilation_allL2_strong K hc (hf.toLp f))
  exact Eventually.of_forall fun n=>weak_zero_gradient_dilated_constant K hc
    (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n) f hf hw

theorem H1_zero_gradient_constant (K : Region dim) (u : H1 K)
    (h : ∀ i : Fin dim,partialMap K.carrier i u.val=0) :
    H1Mass K u∈constantSubspace K := by
  let f := H1Mass K u
  have hw (i : Fin dim) : RobinWeakPartial dim K.carrier f 0 i := by
    intro φ hφ hC hD
    have H := graph_weak K u i φ hφ hC hD
    rw [h i,show bulkPair K φ hφ.continuous 0=0 by unfold bulkPair; simp,bulk_pair_integral] at H
    simpa only [Pi.zero_apply,zero_mul,integral_zero,mul_comm (bulkPartial i φ _)] using H
  have H := weak_zero_gradient_constant K f (Lp.memLp f) hw
  rwa [Lp.toLp_coeFn] at H
#print axioms weak_zero_gradient_dilated_constant
#print axioms weak_zero_gradient_constant
#print axioms H1_zero_gradient_constant
end RobinFull
