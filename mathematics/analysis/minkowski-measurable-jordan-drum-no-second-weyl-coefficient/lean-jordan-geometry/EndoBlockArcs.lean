import EndoActualBoundaryTrace
import EndoSplitArc
noncomputable section
namespace EndoJordan
open Set
open scoped Topology

theorem closedPort_facts (D : ℝ) (q n : ℕ) :
    IsCompact (closedPort D q n) ∧ IsPreconnected (closedPort D q n) ∧
      portalLow D q n∈closedPort D q n ∧ portalHigh D q n∈closedPort D q n ∧
      InjOn Prod.snd (closedPort D q n) ∧
      Prod.snd '' closedPort D q n = Icc (portalY D q n) (portalY D q n+interGap D q n) ∧
      portalY D q n<portalY D q n+interGap D q n := by
  have hg : 0 < interGap D q n := mul_pos (radius_pos _ _ _) (Real.exp_pos _)
  refine ⟨isCompact_singleton.prod isCompact_Icc,isPreconnected_singleton.prod isPreconnected_Icc,
    ⟨rfl,le_rfl,show portalY D q n≤portalY D q n+interGap D q n by linarith⟩,
    ⟨rfl,show portalY D q n≤portalY D q n+interGap D q n by linarith,le_rfl⟩,?_,?_,by linarith⟩
  · intro p hp q' hq h
    have H : p.1=portalX D q n := hp.1
    have H' : q'.1=portalX D q n := hq.1
    exact Prod.ext (H.trans H'.symm) h
  · ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2
    · intro h
      exact ⟨(portalX D q n,t),⟨rfl,h⟩,rfl⟩

theorem outgoing_initial_arc {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) :
    ∃ f, arcEndpoints f (portalLow D q 0) (portalHigh D q 0) ∧
      f '' Icc 0 1=blockTrace D q 0 (A 0) := by
  obtain ⟨f,hf,hfR,hf0⟩ := physical_block_simple_loop hD q 0 (A 0)
  have hsub := (port_in_adjacent_frontiers hD q 0 (A 0) (A 1)).1
  have h0 : f 0∉closedPort D q 0 := by
    rw [hf0]
    intro h
    have H : originX D q 0=portalX D q 0 := h.1
    exact ((origin_strictMono D q) (Nat.zero_lt_succ 0)).ne H
  obtain ⟨hC,hP,hl,hr,hi,hR,hlt⟩ := closedPort_facts D q 0
  obtain ⟨g,hgc,hgi,hgA,hgB,hgR⟩ := loop_exposed_door_arc hf (hfR.symm ▸ hsub) hC hP h0
    hl hr continuous_snd hi hR hlt rfl rfl
  refine ⟨g,⟨hgc,hgi,hgA,hgB⟩,?_⟩
  rw [hgR,hfR,portalSpan_end_open]
  simp [blockTrace]

theorem actual_next_block_empty_port_overlap {D : ℝ} (hD : 0<D) (q n : ℕ) :
    Disjoint (closedPort D q n) (closedPort D q (n+1)) := by
  apply disjoint_left.mpr
  intro z hn hm
  have h : z.1=portalX D q n := hn.1
  have H : z.1=portalX D q (n+1) := hm.1
  have H' : portalX D q n<portalX D q (n+1) :=
    (origin_strictMono D q) (Nat.lt_succ_self _)
  linarith

theorem successive_block_arcs {D : ℝ} (hD : 0<D) (q n : ℕ) (A : ℕ→Bool) :
    ∃ p r : ℝ→Plane,
      (arcEndpoints p (portalLow D q n) (portalLow D q (n+1)) ∧
        arcEndpoints r (portalHigh D q n) (portalHigh D q (n+1)) ∨
       arcEndpoints p (portalLow D q n) (portalHigh D q (n+1)) ∧
        arcEndpoints r (portalHigh D q n) (portalLow D q (n+1))) ∧
      Disjoint (p '' Icc 0 1) (r '' Icc 0 1) ∧
      p '' Icc 0 1∪r '' Icc 0 1=blockTrace D q (n+1) (A (n+1)) := by
  obtain ⟨f,hf,hfR,hf0⟩ := physical_block_simple_loop hD q (n+1) (A (n+1))
  have hiP := (port_in_adjacent_frontiers hD q n (A n) (A (n+1))).2
  have hoP := (port_in_adjacent_frontiers hD q (n+1) (A (n+1)) (A (n+2))).1
  have h0 : f 0∉closedPort D q n := by
    rw [hf0]
    intro h
    have hp := (port_bounds_y hD q n).1
    have h' : portalY D q n≤0 := h.2.1
    linarith
  obtain ⟨hCi,hPi,hl,hr,hi,hR,hlt⟩ := closedPort_facts D q n
  obtain ⟨g,hgc,hgi,hgA,hgB,hgR⟩ := loop_exposed_door_arc hf (hfR.symm ▸ hiP) hCi hPi h0
    hl hr continuous_snd hi hR hlt rfl rfl
  rw [hfR,portalSpan_end_open] at hgR
  obtain ⟨hCo,hPo,hl',hr',hi',hR',hlt'⟩ := closedPort_facts D q (n+1)
  have hd := actual_next_block_empty_port_overlap hD q n
  have hS : closedPort D q (n+1)⊆g '' Icc 0 1 := by
    rw [hgR]
    intro z hz
    exact ⟨hoP hz,fun h => disjoint_left.mp hd
      (show z∈closedPort D q n from ⟨h.1,h.2.1.le,h.2.2.le⟩) hz⟩
  obtain ⟨p,r,hends,hD,hRng⟩ := split_arc_at_door (show arcEndpoints g _ _ from ⟨hgc,hgi,hgA,hgB⟩)
    hS hCo hPo (fun h=>disjoint_left.mp hd hl h) (fun h=>disjoint_left.mp hd hr h)
    hl' hr' continuous_snd hi' hR' hlt' rfl rfl
  rw [portalSpan_end_open,hgR,diff_diff] at hRng
  refine ⟨p,r,hends,hD,?_⟩
  simpa only [blockTrace,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,union_comm] using hRng

#print axioms outgoing_initial_arc
#print axioms successive_block_arcs
end EndoJordan
