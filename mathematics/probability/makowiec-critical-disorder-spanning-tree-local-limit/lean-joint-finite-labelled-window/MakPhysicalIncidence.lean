import MakPhysicalResolvent
import WiredVertexResolvent
open Finset
open scoped ENNReal InnerProductSpace
namespace MakWindow
variable {V E : Type*} [DecidableEq V] [DecidableEq E]
abbrev WG := WiredTransfer.Network
open WiredTransfer (Network edgeGrad graph vertexDelta vertexResolvent vertexLifted vertex_resolvent_weak
  vertex_resolvent_in_graph edgeColumn edgeColumn_pair ℓ2_summable_sq edge_basis_pairing)

structure BoundedIncidence (N : Network V E) where
  inc : V → Finset E
  exactInc : ∀ i e, e∈inc i ↔ N.head e=i ∨ N.tail e=i
  D : ℝ
  D_nonneg : 0 ≤ D
  bound : ∀ i, ∑ e∈inc i, N.conductance e ≤ D

def other (N : Network V E) (i : V) (e : E) : V :=
  if N.head e=i then N.tail e else N.head e

theorem other_iff (N : Network V E) (T : BoundedIncidence N) (i j : V) (e : E) :
    (e∈T.inc i ∧ other N i e=j) ↔
      (N.head e=i ∧ N.tail e=j) ∨ (N.tail e=i ∧ N.head e=j) := by
  rw [T.exactInc]
  unfold other
  split_ifs <;> grind

noncomputable def BoundedIncidence.c {N : Network V E} (T : BoundedIncidence N) (i j : V) : ℝ :=
  ∑ e∈T.inc i, if other N i e=j then N.conductance e else 0

noncomputable def BoundedIncidence.nbr {N : Network V E} (T : BoundedIncidence N) (i : V) : Finset V :=
  (T.inc i).image (other N i)

theorem BoundedIncidence.sum_c {N : Network V E} (T : BoundedIncidence N) (i : V) (f : V→ℝ) :
    (∑ j∈T.nbr i, T.c i j * f j) =
      ∑ e∈T.inc i, N.conductance e * f (other N i e) := by
  simp only [BoundedIncidence.c, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  simp_rw [ite_mul,zero_mul]
  rw [sum_eq_single (other N i e)]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · exact fun h => False.elim (h (mem_image.mpr ⟨e,he,rfl⟩))

theorem BoundedIncidence.c_symm {N : Network V E} (T : BoundedIncidence N) (i j : V) :
    T.c i j = T.c j i := by
  let S := (T.inc i).filter (fun e => other N i e = j)
  let T' := (T.inc j).filter (fun e => other N j e = i)
  have h : S=T' := by
    ext e
    simp only [S,T',mem_filter,other_iff]
    tauto
  unfold BoundedIncidence.c
  change (∑ e∈T.inc i, if other N i e=j then N.conductance e else 0) =
    ∑ e∈T.inc j, if other N j e=i then N.conductance e else 0
  rw [← sum_filter, ← sum_filter]
  exact congrArg (fun U : Finset E => ∑ e∈U, N.conductance e) h

noncomputable def BoundedIncidence.asConductance {N : Network V E} (T : BoundedIncidence N) :
    BoundedConductances V :=
  { c := T.c
    nbr := T.nbr
    D := T.D
    D_nonneg := T.D_nonneg
    nonneg := by
      intro i j
      apply sum_nonneg
      intro e _
      split_ifs
      · exact (N.positive e).le
      · exact le_rfl
    symm := T.c_symm
    zeroOutside := by
      intro i j hj
      apply sum_eq_zero
      intro e he
      apply if_neg
      exact fun h => hj (mem_image.mpr ⟨e,he,h⟩)
    rowBound := by
      intro i
      have h := T.sum_c i (fun _ => 1)
      simpa only [mul_one] using (h.trans_le (by simpa using T.bound i)) }

theorem BoundedIncidence.inner_column {N : Network V E} (T : BoundedIncidence N)
    (u : WiredTransfer.L2 V) (w : WiredTransfer.L2 E) (hw : (u,w)∈graph N) (i : V) :
    ⟪w,edgeColumn N i⟫_ℝ = T.asConductance.laplacian u i := by
  rw [lp.inner_eq_tsum, BoundedConductances.laplacian_apply]
  change (∑' e, ⟪w e,(edgeColumn N i) e⟫_ℝ) =
    ∑ j∈T.nbr i, T.c i j*(u i-u j)
  rw [T.sum_c i (fun j => u i-u j)]
  have he (e : E) : (edgeColumn N i) e =
      Real.sqrt (N.conductance e) * ((if N.head e=i then (1:ℝ) else 0) -
                                    (if N.tail e=i then (1:ℝ) else 0)) := by
    change edgeGrad N (vertexDelta i) e = _
    simp [edgeGrad,vertexDelta,lp.single_apply,Pi.single_apply,eq_comm]
  have hsum : ∀ e∉T.inc i, ⟪w e,(edgeColumn N i) e⟫_ℝ = 0 := by
    intro e h
    have hn : ¬ (N.head e=i ∨ N.tail e=i) := fun z => h ((T.exactInc i e).mpr z)
    push_neg at hn
    simp [he,hn.1,hn.2]
  rw [tsum_eq_sum hsum]
  apply sum_congr rfl
  intro e h
  have hh := (T.exactInc i e).mp h
  have hg := hw e
  change w e = edgeGrad N u e at hg
  rw [he, hg]
  simp only [RCLike.inner_apply, conj_trivial]
  rcases hh with hHead|hTail
  · by_cases hTail : N.tail e=i
    · simp [hHead,hTail,other]
    · simp [hHead,hTail,other,edgeGrad]
      have hs := Real.sq_sqrt (N.positive e).le
      linear_combination (u i - u (N.tail e)) * hs
  · by_cases hHead : N.head e=i
    · simp [hHead,hTail,other]
    · simp [hHead,hTail,other,edgeGrad]
      have hs := Real.sq_sqrt (N.positive e).le
      linear_combination (u i - u (N.head e)) * hs

theorem BoundedIncidence.resolvent_graph_eq {N : Network V E} (T : BoundedIncidence N)
    {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    vertexResolvent N ε x = T.asConductance.resolvent hε x := by
  let C := T.asConductance
  let u := vertexResolvent N ε x
  let L : L2 V →L[ℝ] L2 V := C.laplacian + ε • 1
  have hsolve : L u = x := by
    ext i
    have h := vertex_resolvent_weak N hε x _ (edgeColumn_pair N i)
    change ε*⟪u,vertexDelta i⟫_ℝ+⟪(vertexLifted N ε x).snd,edgeColumn N i⟫_ℝ =
      ⟪x,vertexDelta i⟫_ℝ at h
    have hu : ⟪u,vertexDelta i⟫_ℝ = u i := by
      rw [← real_inner_comm u (vertexDelta i), edge_basis_pairing]
    have hx : ⟪x,vertexDelta i⟫_ℝ = x i := by
      rw [← real_inner_comm x (vertexDelta i), edge_basis_pairing]
    rw [hu,hx] at h
    rw [T.inner_column _ _ (vertex_resolvent_in_graph N ε x)] at h
    change C.laplacian u i + ε*u i = x i
    linarith
  have hunit : IsUnit (1-(C.step hε).operator) := isUnit_one_sub_of_norm_lt_one (C.step_strict hε)
  have hDε : C.D+ε ≠ 0 := (add_pos_of_nonneg_of_pos C.D_nonneg hε).ne'
  let S : L2 V →L[ℝ] L2 V := 1-(C.step hε).operator
  have hS : S u = (C.D+ε)⁻¹ • x := by
    have hh : (C.D+ε) • S u = x := by
      rw [show (C.D+ε) • S u = L u from
        (congrArg (fun A : L2 V →L[ℝ] L2 V => A u) (C.laplacian_shift hε)).symm]
      exact hsolve
    rw [← hh,smul_smul,inv_mul_cancel₀ hDε,one_smul]
  have hk : Ring.inverse S (S u) = u :=
    congrArg (fun A : L2 V →L[ℝ] L2 V => A u) (Ring.inverse_mul_cancel S hunit)
  rw [hS,map_smul] at hk
  exact hk.symm

end MakWindow
