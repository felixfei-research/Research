import WiredFiniteCore
open Set Finset Filter Topology
open scoped ENNReal
namespace WiredTransfer
variable {V E : Type*} [DecidableEq V]

theorem finite_support_energy (N : Network V E) (u : V→ℝ)
    (hu : {v | u v≠0}.Finite) : Summable (fun e=>(edgeGrad N u e)^2) := by
  classical
  let S := hu.toFinset
  let P := fun v : V => fun e : E => if N.head e=v ∨ N.tail e=v then N.conductance e*(u v)^2 else 0
  have hP (v : V) : Summable (P v) := by
    have h : P v=(fun e=>(if N.head e=v ∨ N.tail e=v then N.conductance e else 0)*(u v)^2) := by
      funext e
      unfold P
      split <;> simp
    rw [h]
    exact (N.incidentSummable v).mul_right _
  have hP0 (v e) : 0≤P v e := by
    unfold P
    split
    · exact mul_nonneg (N.positive _).le (sq_nonneg _)
    · norm_num
  have hSum : Summable (fun e=>4*∑ v∈S,P v e) :=
    (summable_sum (s:=S) (fun v _ => hP v)).mul_left 4
  refine Summable.of_nonneg_of_le (fun e=>sq_nonneg _) ?_ hSum
  intro e
  have hh (v) (hv : N.head e=v ∨ N.tail e=v) :
      N.conductance e*(u v)^2 ≤ ∑ v∈S,P v e := by
    by_cases h : v∈S
    · have H := single_le_sum (f:=fun v=>P v e) (fun i _=>hP0 i e) h
      simpa [P,hv] using H
    · have hz : u v=0 := by by_contra hn; exact h ((Set.Finite.mem_toFinset hu).2 hn)
      simp only [hz,zero_pow (by decide : 2≠0),mul_zero]
      exact sum_nonneg (fun i _=>hP0 i e)
  have hH:=hh (N.head e) (Or.inl rfl)
  have hT:=hh (N.tail e) (Or.inr rfl)
  have hL : (u (N.head e)-u (N.tail e))^2 ≤ 2*((u (N.head e))^2+(u (N.tail e))^2) := by
    nlinarith [sq_nonneg (u (N.head e)+u (N.tail e))]
  unfold edgeGrad
  rw [mul_pow,Real.sq_sqrt (N.positive e).le]
  exact (mul_le_mul_of_nonneg_left hL (N.positive e).le).trans (by linarith)

theorem finitely_supported_in_graph (N : Network V E) (u : L2 V)
    (hu : {v | u v≠0}.Finite) :
    ∃ g : L2 E,(u,g)∈graph N :=
  ⟨⟨edgeGrad N u,ℓ2_mk_sq _ (finite_support_energy N u hu)⟩, fun _=>rfl⟩

theorem graph_eq_closure_finite (N : Network V E) :
    (graph N : Set (L2 V×L2 E)) =
      closure {z : L2 V×L2 E | z∈graph N ∧ {v | z.1 v≠0}.Finite} := by
  apply Set.Subset.antisymm
  · intro x hx
    let z : graph N := ⟨x,hx⟩
    apply mem_closure_of_tendsto (cutGraph_tendsto N z)
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with δ hδ
    refine ⟨(positiveCut N z δ).property,?_⟩
    have hp : 0<δ := hδ
    simpa only [positiveCut,max_eq_left hp.le] using cutGraph_finite N z hp
  · exact closure_minimal (fun _ h=>h.1) (graph_closed N)

theorem connected_gradient_kernel (N : Network V E) [Infinite V]
    (hConn : ∀ x y,Relation.ReflTransGen (fun a b=>∃ e,
      (N.head e=a ∧ N.tail e=b) ∨ (N.tail e=a ∧ N.head e=b)) x y)
    {u : L2 V} (hu : (u,0)∈graph N) : u=0 := by
  have hEdge (e : E) : u (N.head e)=u (N.tail e) := by
    have h : 0=edgeGrad N u e := hu e
    unfold edgeGrad at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (Real.sqrt_pos.mpr (N.positive e)).ne')
  have hconst (a b) : u a=u b := by
    induction hConn a b with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e,he|he⟩ := h
      · exact ih.trans (by simpa only [he.1,he.2] using hEdge e)
      · exact ih.trans (by simpa only [he.1,he.2] using (hEdge e).symm)
  ext v
  have hC : Summable (fun _ : V=>(u v)^2) := by
    convert ℓ2_summable_sq u using 1
    funext w
    rw [hconst v w]
  have hz : (u v)^2=0 := by
    by_contra h
    letI : Finite V := Finite.of_summable_const (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)) hC
    exact not_finite V
  simpa using hz

end WiredTransfer
