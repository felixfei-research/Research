import RobinSublevelEndpointCompact
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1200000
def endpointUnion (L U : ℕ→ℝ) := ⋃ k,Ioo (L k) (U k)
theorem nested_endpoint_interval {S : ℕ→ℕ→Set ℝ} {L U : ℕ→ℝ}
    (hN : ∀ n k,(S n k).Nonempty) (hA : ∀ n k,BddAbove (S n k)) (hB : ∀ n k,BddBelow (S n k))
    (hMono : ∀ n,Monotone (S n))
    (hL : ∀ k,Tendsto (fun n=>sInf (S n k)) atTop (𝓝 (L k)))
    (hU : ∀ k,Tendsto (fun n=>sSup (S n k)) atTop (𝓝 (U k))) :
    Antitone L ∧ Monotone U := by
  exact ⟨fun a b h=>le_of_tendsto_of_tendsto' (hL b) (hL a) (fun n=>csInf_le_csInf (hB n b) (hN n a) (hMono n h)),
    fun a b h=>le_of_tendsto_of_tendsto' (hU a) (hU b) (fun n=>csSup_le_csSup (hA n b) (hN n a) (hMono n h))⟩
theorem endpoint_union_open_convex {L U : ℕ→ℝ} (hL : Antitone L) (hU : Monotone U) :
    IsOpen (endpointUnion L U) ∧ Convex ℝ (endpointUnion L U) := by
  refine ⟨isOpen_iUnion (fun k=>isOpen_Ioo),?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp hy
  let k:=max i j
  have hx':x∈Ioo (L k) (U k):=⟨(hL (le_max_left _ _)).trans_lt hi.1,hi.2.trans_le (hU (le_max_left _ _))⟩
  have hy':y∈Ioo (L k) (U k):=⟨(hL (le_max_right _ _)).trans_lt hj.1,hj.2.trans_le (hU (le_max_right _ _))⟩
  exact mem_iUnion.mpr ⟨k,convex_Ioo _ _ hx' hy' ha hb hab⟩
theorem endpoint_union_contains_compact_interval {L U : ℕ→ℝ} (hL : Antitone L) (hU : Monotone U)
    {a b : ℝ} (ha:a∈endpointUnion L U) (hb:b∈endpointUnion L U) :
    ∃ k,L k<a ∧ b<U k := by
  obtain ⟨i,hi⟩:=mem_iUnion.mp ha
  obtain ⟨j,hj⟩:=mem_iUnion.mp hb
  exact ⟨max i j,(hL (le_max_left _ _)).trans_lt hi.1,hj.2.trans_le (hU (le_max_right _ _))⟩
theorem sublevel_limit_compact_inside {S : ℕ→ℕ→Set ℝ} {L U : ℕ→ℝ}
    (hN : ∀ n k,(S n k).Nonempty) (hA : ∀ n k,BddAbove (S n k)) (hB : ∀ n k,BddBelow (S n k))
    (hS : ∀ n k,Convex ℝ (S n k)) (hMono : ∀ n,Monotone (S n))
    (hL : ∀ k,Tendsto (fun n=>sInf (S n k)) atTop (𝓝 (L k)))
    (hU : ∀ k,Tendsto (fun n=>sSup (S n k)) atTop (𝓝 (U k)))
    {a b : ℝ} (ha:a∈endpointUnion L U) (hb:b∈endpointUnion L U) :
    ∃ k,∀ᶠ n in atTop,Icc a b⊆S n k := by
  have H:=nested_endpoint_interval hN hA hB hMono hL hU
  obtain ⟨k,hk,hk'⟩:=endpoint_union_contains_compact_interval H.1 H.2 ha hb
  exact ⟨k,sublevel_interval_eventually_inside (fun n=>hS n k) (fun n=>hN n k) (fun n=>hB n k) (fun n=>hA n k) (hL k) (hU k) hk hk'⟩
theorem sublevel_limit_outside {S : ℕ→ℕ→Set ℝ} {L U : ℕ→ℝ}
    (hN : ∀ n k,(S n k).Nonempty) (hA : ∀ n k,BddAbove (S n k)) (hB : ∀ n k,BddBelow (S n k))
    (hCore : ∀ k,L k<U k)
    (hL : ∀ k,Tendsto (fun n=>sInf (S n k)) atTop (𝓝 (L k)))
    (hU : ∀ k,Tendsto (fun n=>sSup (S n k)) atTop (𝓝 (U k)))
    {x : ℝ} (hx:x∉closure (endpointUnion L U)) (k:ℕ) :
    ∃ δ>0,∀ᶠ n in atTop,Disjoint (Metric.ball x δ) (S n k) := by
  have hx' : x∉Icc (L k) (U k) := by
    intro hn
    apply hx
    apply closure_mono (show Ioo (L k) (U k)⊆endpointUnion L U from fun y hy=>mem_iUnion.mpr ⟨k,hy⟩)
    rwa [closure_Ioo (ne_of_lt (hCore k))]
  by_cases hh : x<L k
  · let δ:=(L k-x)/2
    have hδ:0<δ:=by dsimp [δ];linarith
    have hD:x+δ<L k:=by dsimp [δ];linarith
    refine ⟨δ,hδ,?_⟩
    filter_upwards [(hL k).eventually_const_lt hD] with n hn
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have H:=csInf_le (hB n k) hy'
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    linarith [hy.2]
  · have hh' : U k<x:=by by_contra! H;exact hx' ⟨le_of_not_gt hh,H⟩
    let δ:=(x-U k)/2
    have hδ:0<δ:=by dsimp [δ];linarith
    have hD:U k<x-δ:=by dsimp [δ];linarith
    refine ⟨δ,hδ,?_⟩
    filter_upwards [(hU k).eventually_lt_const hD] with n hn
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have H:=le_csSup (hA n k) hy'
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    linarith [hy.1]
#print axioms nested_endpoint_interval
#print axioms endpoint_union_open_convex
#print axioms endpoint_union_contains_compact_interval
#print axioms sublevel_limit_compact_inside
#print axioms sublevel_limit_outside
end RobinFull
