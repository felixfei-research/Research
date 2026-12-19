import MakPWITLaw
import Mathlib.Combinatorics.SimpleGraph.Walk
open Set Filter Finset
open scoped Topology
namespace MakWindow

theorem pw_arrival_tends_infty (gaps : PWVertex→ℕ→ℝ) (v : PWVertex)
    (hLLN : Tendsto (fun n : ℕ => (∑ i ∈ range n, gaps v i) / n) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ => pwCost gaps (v,k)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  have h := hLLN.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))
  have h' := (tendsto_add_atTop_nat 1).eventually h
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R)
  filter_upwards [h',eventually_ge_atTop N] with k hk hkN
  have hn : (0:ℝ)<(k+1:ℕ) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have hh := (lt_div_iff₀ hn).mp hk
  have hN' : (N:ℝ)≤(k:ℝ) := Nat.cast_le.mpr hkN
  unfold pwCost
  push_cast at hh
  linarith

theorem pw_cost_child_finite (gaps : PWVertex→ℕ→ℝ)
    (v : PWVertex) (S : ℝ)
    (h : Tendsto (fun k : ℕ => pwCost gaps (v,k)) atTop atTop) :
    {k : ℕ | pwCost gaps (v,k) ≤ S}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop S))
  refine (Set.finite_lt_nat N).subset ?_
  intro k hk
  exact Nat.lt_of_not_ge (fun hk' => (not_lt_of_ge hk) (hN k hk'))

def pwCostGraph (gaps : PWVertex→ℕ→ℝ) (S : ℝ) : SimpleGraph PWVertex :=
  { Adj := fun a b => ∃ e : PWEdge, pwCost gaps e ≤ S ∧
      ((pwHead e=a ∧ pwTail e=b) ∨ (pwTail e=a ∧ pwHead e=b))
    symm := by intro a b; rintro ⟨e,h,h'⟩; exact ⟨e,h,by tauto⟩
    loopless := by
      intro a
      rintro ⟨⟨u,k⟩,_,(h|h)⟩
      · have he : u=k::u := h.1.trans h.2.symm
        exact (Nat.succ_ne_self u.length) ((congrArg List.length he).symm)
      · have he : u=k::u := h.2.trans h.1.symm
        exact (Nat.succ_ne_self u.length) ((congrArg List.length he).symm) }

theorem pwCostGraph_localfinite (gaps : PWVertex→ℕ→ℝ) (S : ℝ)
    (h : ∀ v, Tendsto (fun k : ℕ => pwCost gaps (v,k)) atTop atTop)
    (v : PWVertex) :
    ((pwCostGraph gaps S).neighborSet v).Finite := by
  let C := (fun k : ℕ => k::v) '' {k | pwCost gaps (v,k)≤S}
  let P : Set PWVertex := {v.tail}
  refine ((pw_cost_child_finite gaps v S (h v)).image (fun k : ℕ => k::v) |>.union (Set.finite_singleton v.tail)).subset ?_
  intro u hu
  change ∃ e : PWEdge, pwCost gaps e ≤ S ∧
    ((pwHead e=v ∧ pwTail e=u) ∨ (pwTail e=v ∧ pwHead e=u)) at hu
  obtain ⟨⟨a,k⟩,hk,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := hu
  · change a=v at h₁
    subst a
    exact Or.inl ⟨k,hk,h₂⟩
  · exact Or.inr (h₂.symm.trans (congrArg List.tail h₁))

def inHopBall (G : SimpleGraph PWVertex) (r : ℕ) (v : PWVertex) : Set PWVertex :=
  {u | ∃ p : G.Walk v u, p.length≤r}

theorem finite_hopBall_of_neighbors (G : SimpleGraph PWVertex) (h : ∀ x, (G.neighborSet x).Finite)
    (r : ℕ) (v : PWVertex) :
    (inHopBall G r v).Finite := by
  induction r generalizing v with
  | zero =>
    refine (Set.finite_singleton v).subset ?_
    intro u hu
    obtain ⟨p,hp⟩ := hu
    cases p with
    | nil => simp
    | cons _ _ => simp at hp
  | succ r ih =>
    refine ((Set.finite_singleton v).union ((h v).biUnion fun u _ => ih u)).subset ?_
    intro u hu
    obtain ⟨p,hp⟩ := hu
    cases p with
    | nil => exact Or.inl rfl
    | cons hAdj p =>
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨_, Set.mem_iUnion.mpr ⟨hAdj, ?_⟩⟩
      exact ⟨p,by simpa using hp⟩

end MakWindow
