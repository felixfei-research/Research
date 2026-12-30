import ASEP1DRealLpWeakSubsequence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology TopologicalSpace
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem realHilbertBasis_countable {ι H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
    (b:HilbertBasis ι ℝ H):Countable ι:=by
  let U:=fun i:ι=>Metric.ball (b i) (1/2:ℝ)
  have hU:Set.univ.PairwiseDisjoint U:=by
    intro i hi j hj hij
    change Disjoint (U i) (U j)
    rw [Set.disjoint_left]
    intro x hx hy
    change dist x (b i)<1/2 at hx
    change dist x (b j)<1/2 at hy
    have H:=dist_triangle_right (b i) (b j) x
    rw [dist_comm (b i) x,dist_comm (b j) x] at H
    have hdist:dist (b i) (b j)<1:=by linarith
    rw [dist_eq_norm] at hdist
    have E:=norm_sub_sq_real (b i) (b j)
    rw [b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,b.orthonormal.inner_eq_zero hij] at E
    nlinarith [norm_nonneg (b i-b j)]
  exact Set.countable_univ_iff.mp (hU.countable_of_isOpen (fun i hi=>Metric.isOpen_ball) (fun i hi=>⟨b i,Metric.mem_ball_self (by norm_num)⟩))
theorem realHilbert_boundedWeakSubsequence {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F:ℕ→H) (B:ℝ) (hB:0≤B) (hF:∀n,‖F n‖≤B):
    ∃u:H,∃φ:ℕ→ℕ,StrictMono φ∧‖u‖≤B∧∀v:H,Tendsto (fun n=>inner ℝ v (F (φ n))) atTop (𝓝 (inner ℝ v u)):=by
  let K:Submodule ℝ H:=(Submodule.span ℝ (Set.range F)).topologicalClosure
  have hK:IsClosed (K:Set H):=Submodule.isClosed_topologicalClosure _
  letI:CompleteSpace K:=hK.completeSpace_coe
  have hSep:TopologicalSpace.IsSeparable (K:Set H):=(Set.countable_range F).isSeparable.span.closure
  letI:SeparableSpace K:=hSep.separableSpace
  obtain ⟨w,b,hb⟩:=exists_hilbertBasis ℝ K
  letI:Countable w:=realHilbertBasis_countable b
  let G:ℕ→K:=fun n=>⟨F n,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩)⟩
  let X:=fun n=>b.repr (G n)
  have hX:∀n,‖X n‖≤B:=by intro n;unfold X;rw [LinearIsometryEquiv.norm_map];exact hF n
  obtain ⟨x,φ,hφ,hx,hWeak⟩:=realLpBoundedWeakSubsequence X B hB hX
  let u:K:=b.repr.symm x
  have hu:‖u‖≤B:=by unfold u;rw [LinearIsometryEquiv.norm_map];exact hx
  refine ⟨(u:H),φ,hφ,hu,fun v=>?_⟩
  let vK:=K.orthogonalProjection v
  have HW:=hWeak (b.repr vK)
  have hv(n:ℕ):inner ℝ (b.repr vK) (X (φ n))=inner ℝ v (F (φ n)):=by
    unfold X
    rw [LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_orthogonalProjection_eq_of_mem_right (G (φ n)) v
  have hvu:inner ℝ (b.repr vK) x=inner ℝ v (u:H):=by
    rw [←show b.repr u=x by simp [u],LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_orthogonalProjection_eq_of_mem_right u v
  simp_rw [hv,hvu] at HW
  exact HW
#print axioms realHilbertBasis_countable
#print axioms realHilbert_boundedWeakSubsequence
end
end ASEP1D
