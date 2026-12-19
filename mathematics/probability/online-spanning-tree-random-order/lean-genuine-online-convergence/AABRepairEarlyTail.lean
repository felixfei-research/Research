import AABRepairSelected
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}

theorem goodStart_connected_actual [Nonempty (Fin n)] (G : SimpleGraph (Fin n)) {δ : ℝ} (hd : 0 < δ)
    (hg : goodStart δ G) : G.Connected := by
  classical
  let a : Fin n := Classical.choice inferInstance
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨a,?_⟩
  intro b
  by_contra hb
  let f (x : Fin n) : Bool := decide (G.Reachable a x)
  have hleft : a ∈ leftSide f := by simp [leftSide,f,SimpleGraph.Reachable.rfl]
  have hright : b ∈ rightSide f := by simp [rightSide,f,hb]
  have hc : unseenCut G f = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := Finset.mem_filter.mp hx
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp h.1
    have h1 : G.Reachable a x.1 := by simpa [leftSide,f] using hl
    have h2 : ¬ G.Reachable a x.2 := by simpa [rightSide,f] using hr
    exact h2 (h1.trans h.2.reachable)
  have hl : (0:ℝ) < (leftSide f).card := by exact_mod_cast Finset.card_pos.mpr ⟨a,hleft⟩
  have hr : (0:ℝ) < (rightSide f).card := by exact_mod_cast Finset.card_pos.mpr ⟨b,hright⟩
  have H := hg f
  rw [hc,Finset.card_empty,Nat.cast_zero] at H
  exact (not_lt_of_ge H) (by positivity : 0 < δ * (leftSide f).card * (rightSide f).card / 2)

theorem earlyUnseen_disconnect_prob {η : ℝ} (hn : 2≤n) (hη : 0<η) (hη1 : η≤1)
    (hlarge : 80*Real.log n≤η*n) :
    (genuineMarkedArrival (CompleteEdge n)).real {u | ¬(repairUnseenGraph (1-η) u).Connected} ≤
      2*(n:ℝ)⁻¹^4 := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let μ := genuineMarkedArrival (CompleteEdge n)
  let U (_ : ℕ) (u : RepairTape n) := repairUnseenGraph (1-η) u
  have H := all_stage_good_probability μ hn 0 (fun _ => η) U
    (fun _ _ => hη.le) (fun _ _ => hlarge)
    (fun _ _ S _ _ => by
      have h := repairUnseenGraph_markChernoff (n:=n) (t:=1-η) (by linarith) (by linarith) S
      simpa [U] using h)
  simp only [Nat.zero_add, Nat.cast_one,one_mul, Finset.range_one,Finset.mem_singleton,Set.iUnion_iUnion_eq_left] at H
  have H2 : μ.real {u | ¬goodStart η (repairUnseenGraph (1-η) u)} ≤ 2*(n:ℝ)⁻¹^4 := by simpa [U] using H
  refine (measureReal_mono (μ:=μ) ?_ (measure_ne_top μ _)).trans H2
  exact fun u hu hg => hu (goodStart_connected_actual _ hη hg)

#print axioms earlyUnseen_disconnect_prob
