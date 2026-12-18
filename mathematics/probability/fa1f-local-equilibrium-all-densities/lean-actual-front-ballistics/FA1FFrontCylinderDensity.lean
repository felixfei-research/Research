import FA1FFrontShortTime
import Mathlib.Topology.Sequences
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

def truncateState (N : ℕ) (x : State) : State := extendState N (restrictState N x)

lemma truncate_cylinder (m : ℕ) (f : State→ℝ) : prefixObservable m (f ∘ truncateState m) := by
  intro x y h
  have H : restrictState m x=restrictState m y := funext fun i=>h _ i.isLt
  simp only [Function.comp_apply,truncateState]
  rw [H]

theorem truncate_continuous_uniformly (f : State→ℝ) (hf : Continuous f) :
    TendstoUniformly (fun n=>f ∘ truncateState n) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  by_contra! H
  have Bad : ∀ n : ℕ, ∃ N≥n, ∃ x : State, ε≤dist (f x) (f (truncateState N x)) := by
    intro n
    have U : ∃ᶠ N : ℕ in atTop, ∃ x : State, ε≤dist (f x) (f (truncateState N x)) := by simpa only [Filter.Frequently,not_exists,not_le,Function.comp_apply] using H
    exact (frequently_atTop.mp U) n
  choose N HN x hx using Bad
  obtain ⟨v,_,φ,hφ,T⟩ := (isCompact_univ : IsCompact (Set.univ : Set State)).tendsto_subseq
    (fun n=>Set.mem_univ (x n))
  have T2 : Tendsto (fun k=>truncateState (N (φ k)) (x (φ k))) atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have E : ∀ᶠ k : ℕ in atTop, i<N (φ k) := by
      filter_upwards [eventually_gt_atTop i] with k hk
      exact hk.trans_le ((hφ.id_le k).trans (HN (φ k)))
    have K := tendsto_pi_nhds.mp T i
    exact K.congr' (E.mono fun k hk=>(extend_restrict_eq (x (φ k)) hk).symm)
  have T3 : Tendsto (fun k=>dist (f (x (φ k))) (f (truncateState (N (φ k)) (x (φ k))))) atTop (𝓝 0) := by
    have A := hf.continuousAt.tendsto.comp T
    have B := hf.continuousAt.tendsto.comp T2
    simpa only [dist_self] using A.dist B
  have hε' := le_of_tendsto_of_tendsto' (f:=fun _ : ℕ=>ε) tendsto_const_nhds T3 (fun k=>hx (φ k))
  exact (not_le_of_gt he) hε'

end FA1FFront
