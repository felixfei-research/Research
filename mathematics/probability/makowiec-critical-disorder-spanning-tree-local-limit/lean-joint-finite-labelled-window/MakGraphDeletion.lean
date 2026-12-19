import MakGraphVariational
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable def unionNetwork (N : Network V E) (M : Network V F) : Network V (E ⊕ F) :=
  { head := Sum.elim N.head M.head
    tail := Sum.elim N.tail M.tail
    conductance := Sum.elim N.conductance M.conductance
    positive := fun e => Sum.rec N.positive M.positive e
    incidentSummable := fun i => by
      let a : E → ℝ := fun e => if N.head e=i ∨ N.tail e=i then N.conductance e else 0
      let b : F → ℝ := fun e => if M.head e=i ∨ M.tail e=i then M.conductance e else 0
      let f : E ⊕ F → ℝ := Sum.elim a b
      have ha : Summable (f ∘ Sum.inl) := N.incidentSummable i
      have hb : Summable (f ∘ Sum.inr) := M.incidentSummable i
      have h := (ha.hasSum.sum hb.hasSum).summable
      apply h.congr
      intro e
      cases e <;> rfl }

noncomputable def restrictLeft (v : L2 (E ⊕ F)) : L2 E :=
  ⟨fun e => v (.inl e), ℓ2_mk_sq _ ((ℓ2_summable_sq v).comp_injective Sum.inl_injective)⟩
noncomputable def restrictRight (v : L2 (E ⊕ F)) : L2 F :=
  ⟨fun e => v (.inr e), ℓ2_mk_sq _ ((ℓ2_summable_sq v).comp_injective Sum.inr_injective)⟩

noncomputable def joinGrad (u : L2 E) (v : L2 F) : L2 (E ⊕ F) :=
  ⟨Sum.elim u v, by
    apply ℓ2_mk_sq
    let f : E ⊕ F → ℝ := fun z => (Sum.elim u v z)^2
    have ha : Summable (f ∘ Sum.inl) := ℓ2_summable_sq u
    have hb : Summable (f ∘ Sum.inr) := ℓ2_summable_sq v
    exact (ha.hasSum.sum hb.hasSum).summable⟩

theorem norm_partitions (v : L2 (E ⊕ F)) :
    ‖v‖^2 = ‖restrictLeft v‖^2 + ‖restrictRight v‖^2 := by
  simp_rw [ℓ2_norm_sq]
  exact Summable.tsum_sum ((ℓ2_summable_sq v).comp_injective Sum.inl_injective)
    ((ℓ2_summable_sq v).comp_injective Sum.inr_injective)

theorem norm_joinGrad (u : L2 E) (v : L2 F) :
    ‖joinGrad u v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  simp_rw [ℓ2_norm_sq]
  let f : E ⊕ F → ℝ := fun z => (joinGrad u v z)^2
  have ha : Summable (f ∘ Sum.inl) := ℓ2_summable_sq u
  have hb : Summable (f ∘ Sum.inr) := ℓ2_summable_sq v
  exact Summable.tsum_sum ha hb

/-- True closed-form resolvent comparison for deleting an arbitrary countable
edge subnetwork. The upper estimate is finite when the displayed deleted
gradient exists in ℓ²; it is vacuous in the extended-energy complement. -/
theorem physical_resolvent_deletion (N : Network V E) (M : Network V F)
    {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    let Nall := unionNetwork N M
    let u := vertexResolvent N ε x
    let loss := ⟪x,u⟫_ℝ - ⟪x,vertexResolvent Nall ε x⟫_ℝ
    0 ≤ loss ∧ ∀ q : L2 F, (u,q) ∈ graph M → loss ≤ ‖q‖^2 := by
  dsimp
  let Nall := unionNetwork N M
  let u := vertexResolvent N ε x
  let ur := vertexResolvent Nall ε x
  let wr := (vertexLifted Nall ε x).snd
  let w := (vertexLifted N ε x).snd
  have hdr : (ur,wr)∈graph Nall := vertex_resolvent_in_graph Nall ε x
  have hl : (ur,restrictLeft wr)∈graph N := fun e => hdr (.inl e)
  have h0 : (u,w)∈graph N := vertex_resolvent_in_graph N ε x
  change 0 ≤ ⟪x,u⟫_ℝ-⟪x,ur⟫_ℝ ∧
    ∀ q : L2 F, (u,q)∈graph M → ⟪x,u⟫_ℝ-⟪x,ur⟫_ℝ ≤ ‖q‖^2
  constructor
  · have h := objective_le_vertex_resolvent N hε x _ hl
    have he := objective_at_vertex_resolvent Nall hε x
    change objective ε x (ur,wr) = ⟪x,ur⟫_ℝ at he
    change objective ε x (ur,restrictLeft wr) ≤ ⟪x,u⟫_ℝ at h
    unfold objective at h he
    simp only [Prod.fst, Prod.snd] at h he
    rw [norm_partitions] at he
    linarith [sq_nonneg ‖restrictRight wr‖]
  · intro q hq
    have hFull : (u,joinGrad w q)∈graph Nall := by
      intro e
      cases e with
      | inl a => exact h0 a
      | inr a => exact hq a
    have h := objective_le_vertex_resolvent Nall hε x _ hFull
    have he := objective_at_vertex_resolvent N hε x
    change objective ε x (u,w) = ⟪x,u⟫_ℝ at he
    change objective ε x (u,joinGrad w q) ≤ ⟪x,ur⟫_ℝ at h
    unfold objective at h he
    simp only [Prod.fst, Prod.snd] at h he
    rw [norm_joinGrad] at h
    linarith

end MakWindow
