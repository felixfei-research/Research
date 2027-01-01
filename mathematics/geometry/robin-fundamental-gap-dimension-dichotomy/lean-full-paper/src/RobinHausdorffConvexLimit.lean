import RobinSolidShapeContinuity
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 900000
theorem compact_convex_hausdorff_limit (S : ℕ→Set (Point dim)) (K : Set (Point dim))
    (hS : ∀ n,IsCompact (S n)) (hSn : ∀ n,(S n).Nonempty) (hcv : ∀ n,Convex ℝ (S n))
    (hK : IsCompact K) (hKn : K.Nonempty)
    (h : Tendsto (fun n=>hausdorffDist (S n) K) atTop (𝓝 0)) : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  rw [←hK.isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (h.eventually_lt_const (show 0<ε/3 by positivity)).exists
  have hFin := hausdorffEdist_ne_top_of_nonempty_of_bounded (hSn n) hKn (hS n).isBounded hK.isBounded
  have hn' : hausdorffDist K (S n)<ε/3 := by rwa [hausdorffDist_comm]
  obtain ⟨x',hx',hxx⟩ := exists_dist_lt_of_hausdorffDist_lt hx hn' (by rwa [EMetric.hausdorffEdist_comm])
  obtain ⟨y',hy',hyy⟩ := exists_dist_lt_of_hausdorffDist_lt hy hn' (by rwa [EMetric.hausdorffEdist_comm])
  have hz' : a•x'+b•y'∈S n := hcv n hx' hy' ha hb hab
  obtain ⟨z,hz,hzz⟩ := exists_dist_lt_of_hausdorffDist_lt hz' hn hFin
  refine ⟨z,hz,?_⟩
  have hd : dist (a•x+b•y) (a•x'+b•y')≤ε/3 := by
    rw [dist_eq_norm,show a•x+b•y-(a•x'+b•y')=a•(x-x')+b•(y-y') by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
      ←dist_eq_norm,←dist_eq_norm]
    have H1 := mul_le_mul_of_nonneg_left hxx.le ha
    have H2 := mul_le_mul_of_nonneg_left hyy.le hb
    nlinarith [hab]
  exact (dist_triangle _ _ _).trans_lt (by linarith)
theorem hausdorff_common_subset (S : ℕ→Set (Point dim)) (K : Set (Point dim))
    (hS : ∀ n,IsCompact (S n)) (hSn : ∀ n,(S n).Nonempty)
    (hK : IsCompact K) (hKn : K.Nonempty)
    (h : Tendsto (fun n=>hausdorffDist (S n) K) atTop (𝓝 0))
    {B : Set (Point dim)} (hB : ∀ n,B⊆S n) : B⊆K := by
  intro x hx
  rw [←hK.isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (h.eventually_lt_const hε).exists
  exact exists_dist_lt_of_hausdorffDist_lt (hB n hx) hn
    (hausdorffEdist_ne_top_of_nonempty_of_bounded (hSn n) hKn (hS n).isBounded hK.isBounded)
#print axioms compact_convex_hausdorff_limit
#print axioms hausdorff_common_subset
end RobinFull
