import PushyBetheActualInfiniteRouteEnergy

noncomputable section
open scoped BigOperators

namespace PushyBethe

def physicalChildren (b : ℕ) (a : List ℕ) : Finset (List ℕ) :=
  (Finset.range (if a = [] then b+1 else b)).image (fun i => a ++ [i])

abbrev forwardAt (s t a : List ℕ) : Prop :=
  s.length ≤ a.length ∧ a.length < t.length ∧ t.take a.length = a

def traceCurrent (s t : List ℕ) (I : ℝ) (x : List ℕ) : ℝ :=
  if x ∈ physicalTrace s t then I else 0

def physicalDivergence (b : ℕ) (J : List ℕ → ℝ) (a : List ℕ) : ℝ :=
  (∑ x ∈ physicalChildren b a,J x) - J a

private theorem child_length_prefix {b : ℕ} {a x : List ℕ} (h : x ∈ physicalChildren b a) :
    x.length = a.length+1 ∧ x.take a.length = a := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨by simp,List.take_left⟩

private theorem unique_next_edge {b : ℕ} {s t a x : List ℕ} (h : x ∈ physicalChildren b a) :
    x ∈ physicalTrace s t ↔ forwardAt s t a ∧ x = t.take (a.length+1) := by
  obtain ⟨hl,hp⟩ := child_length_prefix h
  rw [physicalTrace_mem,hl]
  constructor
  · intro h
    have hy : t.take a.length = a := by
      calc
        _ = (t.take (a.length+1)).take a.length := by rw [List.take_take,min_eq_left (Nat.le_succ _)]
        _ = _ := by rw [h.2.2,hp]
    exact ⟨⟨by omega,by omega,hy⟩,h.2.2.symm⟩
  · rintro ⟨⟨h₁,h₂,_⟩,he⟩
    exact ⟨by omega,by omega,he.symm⟩

private theorem next_edge_is_available {b : ℕ} {s t a : List ℕ}
    (ht : regularAddress b t) (h : forwardAt s t a) :
    t.take (a.length+1) ∈ physicalChildren b a := by
  have hz : a.length < t.length := h.2.1
  have hi₀ := ht a.length hz
  have hi : t[a.length] < if a = [] then b+1 else b := by
    by_cases ha : a = []
    · simpa [ha] using hi₀
    · have hl : a.length ≠ 0 := fun e => ha (List.length_eq_zero_iff.mp e)
      simpa only [if_neg ha,if_neg hl] using hi₀
  have hf : t.take (a.length+1) = a ++ [t[a.length]] := by
    rw [List.take_succ_eq_append_getElem hz,h.2.2]
  exact Finset.mem_image.mpr ⟨t[a.length],Finset.mem_range.mpr hi,hf.symm⟩

private theorem single_trace_outgoing {b : ℕ} {s t : List ℕ} (ht : regularAddress b t)
    (a : List ℕ) (I : ℝ) :
    (∑ x ∈ physicalChildren b a,traceCurrent s t I x) = if forwardAt s t a then I else 0 := by
  classical
  by_cases ha : forwardAt s t a
  · let y := t.take (a.length+1)
    have hy : y ∈ physicalChildren b a := next_edge_is_available ht ha
    have hp : y ∈ physicalTrace s t := (unique_next_edge hy).mpr ⟨ha,rfl⟩
    rw [if_pos ha]
    calc
      _ = traceCurrent s t I y := by
        refine Finset.sum_eq_single_of_mem y hy (fun x hx hxy => ?_)
        exact if_neg (fun hh => hxy ((unique_next_edge hx).mp hh).2)
      _ = _ := if_pos hp
  · rw [if_neg ha]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    exact if_neg (fun h => ha ((unique_next_edge hx).mp h).1)

/-- Flux carried by a single true directed path has its source and sink
exactly at the endpoints; no transit vertex has a residual divergence. -/
theorem single_trace_incidence {b : ℕ} {s t : List ℕ} (ht : regularAddress b t)
    (hs : t.take s.length = s) (hLt : s.length < t.length) (a : List ℕ) (I : ℝ) :
    physicalDivergence b (traceCurrent s t I) a =
      (if a = s then I else 0) - (if a = t then I else 0) := by
  classical
  rw [physicalDivergence,single_trace_outgoing ht]
  unfold traceCurrent
  have hst : s ≠ t := fun e => (ne_of_lt hLt) (congrArg List.length e)
  by_cases ha : a = s
  · subst a
    have hOut : forwardAt s t s := ⟨le_rfl,hLt,hs⟩
    have hIn : s ∉ physicalTrace s t := fun h => (lt_irrefl _) (physicalTrace_mem.mp h).1
    simp [hOut,hIn,hst]
  · by_cases hc : a = t
    · subst a
      have hOut : ¬ forwardAt s t t := fun h => (lt_irrefl _) h.2.1
      have hIn : t ∈ physicalTrace s t :=
        physicalTrace_mem.mpr ⟨hLt,le_rfl,List.take_of_length_le le_rfl⟩
      simp [hOut,hIn,hst.symm]
    · have hEq : forwardAt s t a ↔ a ∈ physicalTrace s t := by
        rw [physicalTrace_mem]
        constructor
        · rintro ⟨h₁,h₂,h₃⟩
          have h₁' : s.length < a.length := by
            by_contra! hn
            have he : a.length = s.length := le_antisymm hn h₁
            have hss : t.take a.length = s := by rw [he,hs]
            exact ha (h₃.symm.trans hss)
          exact ⟨h₁',h₂.le,h₃⟩
        · rintro ⟨h₁,h₂,h₃⟩
          have h₂' : a.length < t.length := by
            by_contra! hn
            exact hc (h₃.symm.trans (List.take_of_length_le hn))
          exact ⟨h₁.le,h₂',h₃⟩
      simp only [hEq,ha,hc,if_false,sub_self]

variable {V : Type*} {b k : ℕ} (G : Geometry V b k)

private theorem Geometry.strict_route (e : G.Edge) : (G.from e).length < (G.to e).length := by
  have h := (G.length_increment e).1
  omega

def Geometry.localPhysicalEdges (_G : Geometry V b k) (a : List ℕ) : Finset (List ℕ) := insert a (physicalChildren b a)

def Geometry.localAbstractEdges (a : List ℕ) : Finset G.Edge :=
  G.abstractNear (G.localPhysicalEdges a)

theorem Geometry.from_or_to_mem_local {a : List ℕ} {e : G.Edge}
    (h : a = G.from e ∨ a = G.to e) : e ∈ G.localAbstractEdges a := by
  rcases h with h | h
  · subst a
    let x := (G.to e).take ((G.from e).length+1)
    have hp : forwardAt (G.from e) (G.to e) (G.from e) :=
      ⟨le_rfl,G.strict_route e,G.source_prefix_target e⟩
    have hc : x ∈ physicalChildren b (G.from e) :=
      next_edge_is_available (G.addressValid (G.child e)) hp
    have hx : x ∈ G.localPhysicalEdges (G.from e) := Finset.mem_insert_of_mem hc
    exact G.mem_abstractNear.mpr ⟨x,hx,G.mem_fiber.mpr ((unique_next_edge hc).mpr ⟨hp,rfl⟩)⟩
  · subst a
    have hx : G.to e ∈ G.localPhysicalEdges (G.to e) := Finset.mem_insert_self _ _
    have hm : G.to e ∈ G.route e :=
      physicalTrace_mem.mpr ⟨G.strict_route e,le_rfl,List.take_of_length_le le_rfl⟩
    exact G.mem_abstractNear.mpr ⟨G.to e,hx,G.mem_fiber.mpr hm⟩

def Geometry.tokenIncidence (a : List ℕ) : Finset G.Edge := by
  classical
  exact (G.localAbstractEdges a).filter (fun e => a = G.from e ∨ a = G.to e)

theorem Geometry.mem_tokenIncidence {a : List ℕ} {e : G.Edge} :
    e ∈ G.tokenIncidence a ↔ a = G.from e ∨ a = G.to e := by
  classical
  unfold Geometry.tokenIncidence
  exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨G.from_or_to_mem_local h,h⟩⟩

def Geometry.abstractDivergence (I : G.Edge → ℝ) (a : List ℕ) : ℝ :=
  ∑ e ∈ G.tokenIncidence a, ((if a = G.from e then I e else 0) -
    (if a = G.to e then I e else 0))

private theorem restrict_routed_to_local (I : G.Edge → ℝ) {a x : List ℕ}
    (hx : x ∈ G.localPhysicalEdges a) :
    G.routedCurrent I x = ∑ e ∈ G.localAbstractEdges a,traceCurrent (G.from e) (G.to e) (I e) x := by
  classical
  unfold Geometry.routedCurrent
  calc
    _ = ∑ e ∈ G.fiber x,traceCurrent (G.from e) (G.to e) (I e) x := by
      exact Finset.sum_congr rfl (fun e he => (if_pos (G.mem_fiber.mp he)).symm)
    _ = _ := by
      refine Finset.sum_subset (fun e he => G.mem_abstractNear.mpr ⟨x,hx,he⟩) ?_
      intro e _ he
      exact if_neg (fun hm => he (G.mem_fiber.mpr hm))

/-- The full infinite routed current has exactly the abstract divergence:
local summations are finite for every physical vertex, not just under a cutoff. -/
theorem Geometry.routed_preserves_divergence (I : G.Edge → ℝ) (a : List ℕ) :
    physicalDivergence b (G.routedCurrent I) a = G.abstractDivergence I a := by
  classical
  let E := G.localAbstractEdges a
  calc
    _ = (∑ x ∈ physicalChildren b a,∑ e ∈ E,traceCurrent (G.from e) (G.to e) (I e) x) -
        (∑ e ∈ E,traceCurrent (G.from e) (G.to e) (I e) a) := by
      unfold physicalDivergence
      rw [restrict_routed_to_local G I (Finset.mem_insert_self _ _)]
      congr 1
      exact Finset.sum_congr rfl (fun x hx => restrict_routed_to_local G I (Finset.mem_insert_of_mem hx))
    _ = ∑ e ∈ E,physicalDivergence b (traceCurrent (G.from e) (G.to e) (I e)) a := by
      simp only [physicalDivergence,Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    _ = ∑ e ∈ E,((if a = G.from e then I e else 0)-(if a = G.to e then I e else 0)) :=
      Finset.sum_congr rfl (fun e _ =>
        single_trace_incidence (G.addressValid (G.child e)) (G.source_prefix_target e)
          (G.strict_route e) a (I e))
    _ = _ := by
      unfold Geometry.abstractDivergence
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro e _ h
      have hp : ¬ (a = G.from e ∨ a = G.to e) := fun h' => h (G.mem_tokenIncidence.mpr h')
      rw [if_neg (fun h' => hp (Or.inl h')),if_neg (fun h' => hp (Or.inr h')),sub_self]

end PushyBethe
