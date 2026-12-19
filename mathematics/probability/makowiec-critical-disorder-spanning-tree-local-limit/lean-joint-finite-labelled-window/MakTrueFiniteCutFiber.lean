import MakOrientAlign
open Filter Finset MeasureTheory Set
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

theorem true_finite_fiber_cut_entry
    (μ : Measure Ω) (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n)
    (β : ℕ→ℝ) (hβ : ∀ n,0≤β n) (hX : ∀ n ω e,0≤c n ω e)
    (hc : ∀ n e,Measurable (fun ω => c n ω e)) (ho : ∀ n i,MeasurableSet {ω | o n ω=i})
    (e : ∀ n,Ω→finiteRelabel n) (he : ∀ n,Measurable (e n))
    (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin) (Q : BondShape)
    (ω : Ω) (n R D : ℕ) {ε : ℝ} (hε : 0<ε)
    (i j : FiberIndex Q) :
    let W := finitePhysicalFiber μ n (c n) (o n) (β n) (hβ n) (hX n) (hc n) (ho n)
      (e n) (he n) S r Rmin hS Q
    let T := (canonicalFiniteCut (c n ω) (β n) R D (hβ n) (hX n ω)).lift (e n ω)
    let N := liftNetwork (e n ω) (physicalDegreeCut (completeConductanceNetwork (c n ω) (β n))
      (completeLow (c n ω) R) (completeInc (c n ω) (β n) R) D)
    let F (z : PWVertex×PWVertex) := orientedBond z.1 z.2
      (Real.exp (-β n*embeddedPairCost c ω (fun m => e m ω) z.1 z.2 n))
    ω∈W.active →
    W.cut ε R D ω i j =
      if i.val.2∈T.nbr i.val.1 ∧ j.val.2∈T.nbr j.val.1 then ⟪F i.val,vertexResolvent N ε (F j.val)⟫_ℝ else 0 := by
  classical
  dsimp only
  let W := finitePhysicalFiber μ n (c n) (o n) (β n) (hβ n) (hX n) (hc n) (ho n)
    (e n) (he n) S r Rmin hS Q
  let N := completeConductanceNetwork (c n ω) (β n)
  let P := degreeKeep N (completeLow (c n ω) R) (fun u => (completeInc (c n ω) (β n) R u).card) D
  let T := canonicalFiniteCut (c n ω) (β n) R D (hβ n) (hX n ω)
  let U i := finitePairPreimage (e n ω) (o n ω) (i : FiberIndex Q).val.1
  let V i := finitePairPreimage (e n ω) (o n ω) (i : FiberIndex Q).val.2
  intro hA
  let A := completeCostPatch (c n ω) S r (o n ω)
  have hQ : chartBondPairs A (e n ω)=Q := hA
  have heuv (i : FiberIndex Q) : e n ω (U i)=i.val.1 ∧ e n ω (V i)=i.val.2 := by
    have hh : i.val∈chartBondPairs A (e n ω) := hQ.symm ▸ i.property
    obtain ⟨a,_,z,_,ha,hz,_,_⟩ := (chartBondPairs_mem _ _ _).mp hh
    simp only [U,V,preimage_read _ _ _ _ ha,preimage_read _ _ _ _ hz]
    exact ⟨ha,hz⟩
  have hneq (i : FiberIndex Q) : i.val.1≠i.val.2 := by
    have hh : i.val∈chartBondPairs A (e n ω) := hQ.symm ▸ i.property
    obtain ⟨_,_,_,_,_,_,_,h⟩ := (chartBondPairs_mem _ _ _).mp hh
    exact fun he => (lt_irrefl _ (he ▸ h)).elim
  have hslt (i : FiberIndex Q) : W.slot ω i=s(U i,V i) := by
    change completeFiberEdge A (e n ω) (o n ω) i.val=_
    have hh : i.val∈chartBondPairs A (e n ω) := hQ.symm ▸ i.property
    simp [completeFiberEdge,hh,U,V]
  have hjoin (i : FiberIndex Q) : joins N (U i) (V i) (W.slot ω i) :=
    (complete_joins _ _ _ _ _).mpr (hslt i)
  have hu (i : FiberIndex Q) (f : Sym2 (vertexAt n)) : joins N (U i) (V i) f → f=W.slot ω i :=
    fun h => ((complete_joins _ _ _ _ _).mp h).trans (hslt i).symm
  have halign (i : FiberIndex Q) :
      incidence (liftNetwork (e n ω) N) (W.slot ω i) =
      W.sign ω i • orientedBond (e n ω (U i)) (e n ω (V i)) (N.conductance (W.slot ω i)) := by
    have h : joins (liftNetwork (e n ω) N) (e n ω (U i)) (e n ω (V i)) (W.slot ω i) := by
      rcases hjoin i with h|h
      · exact Or.inl ⟨congrArg (e n ω) h.1,congrArg (e n ω) h.2⟩
      · exact Or.inr ⟨congrArg (e n ω) h.1,congrArg (e n ω) h.2⟩
    have ho := align_incidence (liftNetwork (e n ω) N) _ _ _ (by
      rw [(heuv i).1,(heuv i).2]; exact hneq i) h
    rw [(heuv i).1] at ho ⊢
    exact ho
  have hC (i : FiberIndex Q) : N.conductance (W.slot ω i) =
      Real.exp (-β n*embeddedPairCost c ω (fun m => e m ω) i.val.1 i.val.2 n) := by
    rw [embedded_pair_cost_read c ω _ _ _ n (U i) (V i) (heuv i).1 (heuv i).2,hslt i]
    rfl
  change censorOrient W.active W.sign (fun ω => retainedCutMatrix _ _ ε _) ω i j = _
  have hA' : ω∈W.active := hA
  simp only [censorOrient,if_pos hA']
  have hh := sign_cut_entry_is_lifted N P T (e n ω) (W.slot ω) (W.sign ω) U V hjoin hu
     (W.signSq ω) halign hε i j
  simpa only [(heuv i).1,(heuv i).2,(heuv j).1,(heuv j).2,hC i,hC j] using hh

end MakWindow
