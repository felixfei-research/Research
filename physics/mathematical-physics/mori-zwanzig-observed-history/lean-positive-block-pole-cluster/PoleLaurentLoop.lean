import PoleLaurent
noncomputable section
set_option maxHeartbeats 1000000
namespace MZPoleCluster
open Set Filter Function Complex Metric
open scoped BigOperators Topology Real
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem principal_circle {a c : ℂ} {r : ℝ} (ha : a∈ball c r)
    (n : ℕ) (v : ℕ→V) :
    (∮ z in C(c,r), principalPart a n v z) =
      (2*π*Complex.I : ℂ) • if n=0 then 0 else v (n-1) := by
  have hr : 0≤r := (dist_nonneg.trans_lt ha).le
  have hne (z : ℂ) (hz : z∈sphere c r) : z-a≠0 := by
    intro ht
    have e := sub_eq_zero.mp ht
    subst z
    exact (mem_ball.mp ha).ne (mem_sphere.mp hz)
  have hc (j : ℕ) : ContinuousOn (fun z : ℂ => (z-a)^((j:ℤ)-(n:ℤ)) • v j) (sphere c r) := by
    have hv : ContinuousOn (fun z : ℂ => z-a) (sphere c r) := continuousOn_id.sub continuousOn_const
    exact (hv.zpow₀ _ (fun z hz => Or.inl (hne z hz))).smul continuousOn_const
  have hi (j : ℕ) : CircleIntegrable (fun z => (z-a)^((j:ℤ)-(n:ℤ)) • v j) c r :=
    (hc j).circleIntegrable hr
  have hsum (s : Finset ℕ) :
      (∮ z in C(c,r), ∑ j ∈ s,(z-a)^((j:ℤ)-(n:ℤ)) • v j) =
        ∑ j ∈ s, (∮ z in C(c,r), (z-a)^((j:ℤ)-(n:ℤ)) • v j) := by
    induction s using Finset.induction_on with
    | empty => simp [circleIntegral]
    | insert b s hb IH =>
      simp only [Finset.sum_insert hb]
      rw [circleIntegral.integral_add (hi b) ?_,IH]
      exact (continuousOn_finset_sum _ fun j _ => hc j).circleIntegrable hr
  change (∮ z in C(c,r), ∑ j ∈ Finset.range n, (z-a)^((j:ℤ)-(n:ℤ)) • v j) = _
  rw [hsum]
  simp_rw [circleIntegral.integral_smul_const]
  by_cases hn : n=0
  · simp [hn]
  rw [if_neg hn,Finset.sum_eq_single (n-1)]
  · have h : (↑(n-1):ℤ)-(n:ℤ) = -1 := by omega
    simp only [h,zpow_neg_one,circleIntegral.integral_sub_inv_of_mem_ball ha]
  · intro j hj hne
    rw [circleIntegral.integral_sub_zpow_of_ne (by omega : (j:ℤ)-(n:ℤ) ≠ -1)]
    simp
  · simp [show n-1<n by omega]
#print axioms principal_circle
end MZPoleCluster
