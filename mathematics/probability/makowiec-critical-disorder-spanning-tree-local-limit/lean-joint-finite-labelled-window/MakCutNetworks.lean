import MakEmbedding
import MakGraphDeletion
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable def subNetwork (N : Network V E) (P : E→Prop) : Network V {e // P e} :=
  { head := fun e => N.head e.val
    tail := fun e => N.tail e.val
    conductance := fun e => N.conductance e.val
    positive := fun e => N.positive e.val
    incidentSummable := fun v => (N.incidentSummable v).comp_injective Subtype.val_injective }

noncomputable def reindexNetwork (N : Network V E) (e : F ≃ E) : Network V F :=
  { head := fun i => N.head (e i)
    tail := fun i => N.tail (e i)
    conductance := fun i => N.conductance (e i)
    positive := fun i => N.positive (e i)
    incidentSummable := fun v => (N.incidentSummable v).comp_injective e.injective }

theorem restrict_relabel_eq_extend (e : F ≃ E) (w : L2 E) :
    restrictL2 e.toEmbedding w = extendL2 e.symm.toEmbedding w := by
  ext i
  change w (e i) = extendL2 e.symm.toEmbedding w i
  simpa using (extendL2_apply e.symm.toEmbedding w (e i)).symm

theorem vertex_resolvent_edge_reindex (N : Network V E) (e : F≃E) {ε : ℝ} (hε : 0<ε)
    (x : L2 V) : vertexResolvent (reindexNetwork N e) ε x = vertexResolvent N ε x := by
  let u := vertexResolvent N ε x
  let w := (vertexLifted N ε x).snd
  have h0 : (u,w)∈graph N := vertex_resolvent_in_graph N ε x
  symm
  apply vertex_weak_unique (reindexNetwork N e) hε x _ (restrictL2 e.toEmbedding w)
  · exact fun j => h0 (e j)
  · intro z hz
    have hh : (z.1,restrictL2 e.symm.toEmbedding z.2)∈graph N := by
      intro j
      have h := hz (e.symm j)
      change z.2 (e.symm j) = edgeGrad (reindexNetwork N e) z.1 (e.symm j) at h
      simpa [edgeGrad,reindexNetwork,restrictL2] using h
    change ε*⟪u,z.1⟫_ℝ + ⟪restrictL2 e.toEmbedding w,z.2⟫_ℝ = ⟪x,z.1⟫_ℝ
    rw [restrict_relabel_eq_extend,extend_inner]
    exact vertex_resolvent_weak N hε x _ hh

theorem network_eq_of_fields (N M : Network V E)
    (hh : N.head=M.head) (ht : N.tail=M.tail) (hc : N.conductance=M.conductance) :
    N=M := by
  cases N
  cases M
  congr

theorem union_subNetwork_is_reindex (N : Network V E) (P : E→Prop) [DecidablePred P] :
    unionNetwork (subNetwork N P) (subNetwork N fun e => ¬P e) =
      reindexNetwork N (Equiv.sumCompl P) := by
  apply network_eq_of_fields <;> funext e <;> cases e <;> rfl

theorem vertex_resolvent_split (N : Network V E) (P : E→Prop) [DecidablePred P]
    {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    vertexResolvent (unionNetwork (subNetwork N P) (subNetwork N fun e => ¬P e)) ε x =
      vertexResolvent N ε x := by
  rw [union_subNetwork_is_reindex]
  exact vertex_resolvent_edge_reindex N _ hε x
end MakWindow
