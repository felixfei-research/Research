import MakPhysicalFiberLimit
open MeasureTheory Set Finset Filter
open scoped Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev BondShape := Finset (PWVertex×PWVertex)
abbrev FiberIndex (Q : BondShape) := {z // z∈Q}

theorem finite_fiber_injections {U : Type*} [DecidableEq U]
    (A : CostPatch U) (e : U↪PWVertex) (o : U) (Q : BondShape)
    (hQ : chartBondPairs A e=Q) :
    Function.Injective (fun i : FiberIndex Q => completeFiberEdge A e o i.val) := by
  classical
  intro i j he
  apply Subtype.ext
  have hi : i.val∈chartBondPairs A e := hQ.symm ▸ i.property
  have hj : j.val∈chartBondPairs A e := hQ.symm ▸ j.property
  have hit := (chartBondPairs_mem A e i.val).mp hi
  have hjt := (chartBondPairs_mem A e j.val).mp hj
  obtain ⟨a,_,b,_,ha,hb,_,hi'⟩ := hit
  obtain ⟨c,_,d,_,hc,hd,_,hj'⟩ := hjt
  have he₁ : completeFiberEdge A e o i.val=s(a,b) := by
    simp [completeFiberEdge,hi,preimage_read _ _ _ _ ha,preimage_read _ _ _ _ hb]
  have he₂ : completeFiberEdge A e o j.val=s(c,d) := by
    simp [completeFiberEdge,hj,preimage_read _ _ _ _ hc,preimage_read _ _ _ _ hd]
  change completeFiberEdge A e o i.val=completeFiberEdge A e o j.val at he
  rw [he₁,he₂,Sym2.mk_eq_mk_iff] at he
  apply both_orientations_unique i.val j.val hi' hj'
  rcases he with h|h
  · rw [Sym2.mk_eq_mk_iff]
    left
    exact Prod.ext (ha.symm.trans ((congrArg (fun p => e p.1) h).trans hc))
      (hb.symm.trans ((congrArg (fun p => e p.2) h).trans hd))
  · rw [Sym2.mk_eq_mk_iff]
    right
    exact Prod.ext (ha.symm.trans ((congrArg (fun p => e p.1) h).trans hd))
      (hb.symm.trans ((congrArg (fun p => e p.2) h).trans hc))

theorem finite_real_shape_hop (n : ℕ) (c : Ω→Sym2 (vertexAt n)→ℝ) (o : Ω→vertexAt n)
    (R : ℝ) (r : ℕ) (hc : ∀ e,Measurable (fun ω => c ω e))
    (e : Ω→finiteRelabel n) (he : Measurable e)
    (ho : ∀ i,MeasurableSet {ω | o ω=i}) :
    @Measurable Ω BondShape _ ⊤ (fun ω => chartBondPairs (completeCostPatch (c ω) R r (o ω)) (e ω)) := by
  let A := fun j ω => completeCostPatch (c ω) R r j
  have hf (j : vertexAt n) := measurable_completeCostPatch c R r j hc
  have hA : MeasurableCostPatch (fun ω => A (o ω) ω) := by
    refine ⟨?_,(hf 0).adjacent,(hf 0).cost⟩
    intro i
    have heq : {ω | i∈(A (o ω) ω).vertices} =
        ⋃ j : vertexAt n,{ω | o ω=j} ∩ {ω | i∈(A j ω).vertices} := by
      ext ω
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
      exact ⟨fun h => ⟨o ω,rfl,h⟩,fun ⟨j,h,h'⟩ => h.symm ▸ h'⟩
    rw [heq]
    exact MeasurableSet.iUnion fun j => (ho j).inter ((hf j).vertices i)
  apply chart_bond_set_measurable _ hA e
  intro i j
  have hSet : {ω | e ω i=j} = e ⁻¹' {f : finiteRelabel n | f i=j} := rfl
  rw [hSet]
  exact he (by trivial : MeasurableSet {f : finiteRelabel n | f i=j})

theorem finite_preimage_meas (n : ℕ) (e : Ω→finiteRelabel n) (he : Measurable e)
    (o : Ω→vertexAt n) (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (v : PWVertex) (i : vertexAt n) :
    MeasurableSet {ω | finitePairPreimage (e ω) (o ω) v=i} := by
  have h : {ω | finitePairPreimage (e ω) (o ω) v=i} =
      ⋃ f : finiteRelabel n, ⋃ j : vertexAt n, ⋃ _ : finitePairPreimage f j v=i,
        {ω | e ω=f} ∩ {ω | o ω=j} := by
    ext ω
    simp only [mem_iUnion,mem_setOf_eq,mem_inter_iff]
    exact ⟨fun h => ⟨e ω,o ω,h,rfl,rfl⟩,fun ⟨f,j,h,hf,hj⟩ => by simpa [hf,hj]⟩
  rw [h]
  exact MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (he (by trivial : MeasurableSet ({f} : Set (finiteRelabel n)))).inter (ho j)

end MakWindow

namespace MakWindow
open MeasureTheory Set Finset Filter WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]
theorem pair_event_meas {U V : Type*} [Countable U] [Countable V]
    (u : Ω→U) (v : Ω→V) (hu : ∀ i,MeasurableSet {ω | u ω=i}) (hv : ∀ j,MeasurableSet {ω | v ω=j})
    (P : U→V→Prop) : MeasurableSet {ω | P (u ω) (v ω)} := by
  have he : {ω | P (u ω) (v ω)} =
      ⋃ i : U,⋃ j : V,⋃ _ : P i j,{ω | u ω=i} ∩ {ω | v ω=j} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨u ω,v ω,h,rfl,rfl⟩,fun ⟨i,j,h,hi,hj⟩ => hi.symm ▸ hj.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (hu i).inter (hv j)

noncomputable def finitePhysicalFiber
    (μ : Measure Ω) (n : ℕ) (c : Ω→Sym2 (vertexAt n)→ℝ) (o : Ω→vertexAt n)
    (b : ℝ) (hb : 0≤b) (hX : ∀ ω e,0≤c ω e)
    (hc : ∀ e,Measurable (fun ω => c ω e)) (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (e : Ω→finiteRelabel n) (he : Measurable e) (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin)
    (Q : BondShape) :
    PhysicalFiber μ (finiteEnv n c o b hb hX hc ho) (FiberIndex Q) := by
  classical
  let A ω := completeCostPatch (c ω) S r (o ω)
  let J ω := chartBondPairs (A ω) (e ω)
  let slot (ω : Ω) (i : FiberIndex Q) := completeFiberEdge (A ω) (e ω) (o ω) i.val
  let active := {ω | J ω=Q}
  let sig (ω : Ω) (i : FiberIndex Q) : ℝ := if e ω ((slot ω i).out.1)=i.val.1 then 1 else -1
  have hJ := finite_real_shape_hop n c o S r hc e he ho
  have hPair (i : FiberIndex Q) : MeasurableSet {ω | i.val∈J ω} := hJ (by trivial : @MeasurableSet BondShape ⊤ {q | i.val∈q})
  have hSlot (i : FiberIndex Q) (f : Sym2 (vertexAt n)) : MeasurableSet {ω | slot ω i=f} := by
    have hT : {ω | slot ω i=f} =
        ({ω | i.val∈J ω} ∩
          {ω | s(finitePairPreimage (e ω) (o ω) i.val.1,finitePairPreimage (e ω) (o ω) i.val.2)=f}) ∪
          ({ω | i.val∈J ω}ᶜ ∩ {ω | s(o ω,o ω)=f}) := by
      ext ω
      simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff,slot,completeFiberEdge,J]
      split_ifs <;> tauto
    rw [hT]
    exact ((hPair i).inter (pair_event_meas _ _ (finite_preimage_meas n e he o ho i.val.1)
      (finite_preimage_meas n e he o ho i.val.2) (fun u v => s(u,v)=f))).union
      ((hPair i).compl.inter (pair_event_meas o o ho ho (fun u v => s(u,v)=f)))
  let choices (ω : Ω) : Option (FiberIndex Q↪Sym2 (vertexAt n)) :=
    if h : ω∈active then some ⟨slot ω,finite_fiber_injections (A ω) (e ω) (o ω) Q h⟩ else none
  let B (ω : Ω) (v : vertexAt n) := walkBall (completeCutGraph (c ω) S) r v
  let B₂ (ω : Ω) (v : vertexAt n) := walkBall (completeCutGraph (c ω) S) (r+r) v
  have hReal (ω : Ω) (i : FiberIndex Q) := complete_real_slot (c ω) b S r (e ω) (o ω) i.val
  refine ⟨slot,active,choices,?_,?_,sig,?_,?_,B,B₂,?_,?_,?_,?_,fun ω i => (slot ω i).out.1,?_,?_,?_,Rmin,?_⟩
  · intro ω hw
    exact ⟨⟨slot ω,finite_fiber_injections (A ω) (e ω) (o ω) Q hw⟩,dif_pos hw,fun _ => rfl⟩
  · intro ω hw
    exact dif_neg hw
  · intro ω i
    unfold sig
    split_ifs <;> norm_num
  · intro i
    apply Measurable.ite _ measurable_const measurable_const
    apply pair_event_meas e (slot · i) (P := fun m edge => m edge.out.1=i.val.1)
    · intro f
      exact he (by trivial : MeasurableSet ({f} : Set (finiteRelabel n)))
    · exact hSlot i
  · intro i j
    exact (measurable_completeCostPatch c S r i hc).vertices j
  · intro i j
    exact (measurable_completeCostPatch c S (r+r) i hc).vertices j
  · intro ω i j h
    obtain ⟨p,hp⟩ := mem_walkBall.mp h
    exact mem_walkBall.mpr ⟨p.reverse,by simpa using hp⟩
  · intro ω i j h k hk
    obtain ⟨p,hp⟩ := mem_walkBall.mp h
    obtain ⟨q,hq⟩ := mem_walkBall.mp hk
    exact mem_walkBall.mpr ⟨p.append q,by simpa using Nat.add_le_add hp hq⟩
  · exact fun ω i => (hReal ω i).1.1
  · exact fun _ _ => Or.inl rfl
  · exact fun ω _ i => (hReal ω i).1
  · intro R hR ω hw i
    have hp : i.val∈J ω := (show J ω=Q from hw).symm ▸ i.property
    have hl := ((hReal ω i).2 hp).1
    exact ⟨hl.1,hl.2.trans (hS.trans (Nat.cast_le.mpr hR))⟩
end MakWindow
