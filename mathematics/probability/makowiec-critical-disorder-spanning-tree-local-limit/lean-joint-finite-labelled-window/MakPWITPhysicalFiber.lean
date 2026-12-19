import MakFinitePhysicalFiber
open Set Finset Filter MeasureTheory
open scoped Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

theorem pwit_real_shape_meas (g : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (S : ℝ) (r : ℕ) (hg : ∀ v k,Measurable (fun ω => g ω v k)) :
    @Measurable Ω BondShape _ ⊤ (fun ω => chartBondPairs
      (pwitCostPatch (g ω) (arr ω) S r []) (Function.Embedding.refl _)) :=
  chart_bond_set_measurable _ (measurable_pwitCostPatch g arr S r [] hg)
    (fun _ => Function.Embedding.refl _) (fun _ _ => MeasurableSet.const _)

noncomputable def realPWITBond (z : PWVertex×PWVertex) : PWEdge := by
  classical
  exact if h : ∃ f : PWEdge,pwHead f=z.1 ∧ pwTail f=z.2 ∨ pwTail f=z.1 ∧ pwHead f=z.2
    then h.choose else ([],0)

theorem pwitFiberEdge_eq_real (g : PWVertex→ℕ→ℝ)
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop)
    (S : ℝ) (r : ℕ) (z : PWVertex×PWVertex) :
    pwitFiberEdge g arr S r z=realPWITBond z := rfl

theorem pwit_fiber_injections (g : PWVertex→ℕ→ℝ)
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop)
    (S : ℝ) (r : ℕ) (Q : BondShape)
    (hQ : chartBondPairs (pwitCostPatch g arr S r []) (Function.Embedding.refl _)=Q) :
    Function.Injective (fun i : FiberIndex Q => realPWITBond i.val) := by
  intro i j h
  apply Subtype.ext
  have hi : i.val∈chartBondPairs (pwitCostPatch g arr S r []) (Function.Embedding.refl _) :=
    hQ.symm ▸ i.property
  have hj : j.val∈chartBondPairs (pwitCostPatch g arr S r []) (Function.Embedding.refl _) :=
    hQ.symm ▸ j.property
  have h_i := (pwit_real_slot g arr S r i.val hi).2
  have h_j := (pwit_real_slot g arr S r j.val hj).2
  simp only [pwitFiberEdge_eq_real] at h_i h_j
  change realPWITBond i.val=realPWITBond j.val at h
  rw [h] at h_i
  obtain ⟨_,_,_,_,_,_,_,hi'⟩ := (chartBondPairs_mem _ _ _).mp hi
  obtain ⟨_,_,_,_,_,_,_,hj'⟩ := (chartBondPairs_mem _ _ _).mp hj
  apply both_orientations_unique i.val j.val hi' hj'
  rcases h_i with h1|h1 <;> rcases h_j with h2|h2
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inl (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)))
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inr (Prod.ext (h1.1.symm.trans h2.2) (h1.2.symm.trans h2.1)))
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inr (Prod.ext (h1.1.symm.trans h2.2) (h1.2.symm.trans h2.1)))
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inl (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)))

noncomputable def pwitPhysicalFiber (μ : Measure Ω) (g : Ω→PWVertex→ℕ→ℝ) (b : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b*pwCost (g ω) (v,k))))
    (hb : 0≤b) (hX : ∀ ω f,0≤pwCost (g ω) f)
    (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin) (Q : BondShape) :
    PhysicalFiber μ (pwitEnv g b arr hs hb hX hg) (FiberIndex Q) := by
  classical
  let A ω := pwitCostPatch (g ω) (arr ω) S r []
  let J ω := chartBondPairs (A ω) (Function.Embedding.refl _)
  let active := {ω | J ω=Q}
  let slot (ω : Ω) (i : FiberIndex Q) : PWEdge := if ω∈active then realPWITBond i.val else ([],0)
  let choices (ω : Ω) : Option (FiberIndex Q↪PWEdge) :=
    if h : ω∈active then some ⟨fun i => realPWITBond i.val,pwit_fiber_injections (g ω) (arr ω) S r Q h⟩ else none
  let sig (ω : Ω) (i : FiberIndex Q) : ℝ := if pwHead (slot ω i)=i.val.1 then 1 else -1
  let B (ω : Ω) (v : PWVertex) := actualWindowBall (pwCostGraph (g ω) S)
    (pwCostGraph_localfinite (g ω) S (arr ω)) r v
  let B₂ (ω : Ω) (v : PWVertex) := actualWindowBall (pwCostGraph (g ω) S)
    (pwCostGraph_localfinite (g ω) S (arr ω)) (r+r) v
  have hJ := pwit_real_shape_meas g arr S r hg
  have hActive : MeasurableSet active :=
    hJ (by trivial : @MeasurableSet BondShape ⊤ {Q})
  have hPoint (ω : Ω) (hw : ω∈active) (i : FiberIndex Q) :
      pwCost (g ω) (slot ω i)≤S ∧
      (pwHead (slot ω i)=i.val.1 ∧ pwTail (slot ω i)=i.val.2 ∨
        pwTail (slot ω i)=i.val.1 ∧ pwHead (slot ω i)=i.val.2) := by
    have hp : i.val∈J ω := (show J ω=Q from hw).symm ▸ i.property
    simpa [slot,hw,pwitFiberEdge_eq_real] using pwit_real_slot (g ω) (arr ω) S r i.val hp
  have hEnds (ω : Ω) (hw : ω∈active) (i : FiberIndex Q) :
      pwHead (slot ω i)∈B ω [] ∧ pwTail (slot ω i)∈B ω [] := by
    have hp : i.val∈J ω := (show J ω=Q from hw).symm ▸ i.property
    obtain ⟨a,ha,c,hc,hea,hec,_,_⟩ := (chartBondPairs_mem _ _ _).mp hp
    change a=i.val.1 at hea
    change c=i.val.2 at hec
    have h := (hPoint ω hw i).2
    rcases h with h|h
    · exact ⟨(hea.trans h.1.symm) ▸ ha,(hec.trans h.2.symm) ▸ hc⟩
    · exact ⟨(hec.trans h.2.symm) ▸ hc,(hea.trans h.1.symm) ▸ ha⟩
  refine ⟨slot,active,choices,?_,?_,sig,?_,?_,B,B₂,?_,?_,?_,?_,fun ω i => pwHead (slot ω i),?_,?_,?_,Rmin,?_⟩
  · intro ω hw
    exact ⟨⟨fun i => realPWITBond i.val,pwit_fiber_injections (g ω) (arr ω) S r Q hw⟩,dif_pos hw,
      fun i => (if_pos hw).symm⟩
  · intro ω hw
    exact dif_neg hw
  · intro ω i
    unfold sig
    split_ifs <;> norm_num
  · intro i
    have he : (fun ω => sig ω i) = fun ω =>
      if ω∈active then (if pwHead (realPWITBond i.val)=i.val.1 then (1:ℝ) else -1)
      else (if pwHead ([],0)=i.val.1 then 1 else -1) := by
        funext ω
        by_cases h : ω∈active <;> simp [sig,slot,h]
    rw [he]
    exact Measurable.ite hActive measurable_const measurable_const
  · intro i j
    exact (measurable_pwitCostPatch g arr S r i hg).vertices j
  · intro i j
    exact (measurable_pwitCostPatch g arr S (r+r) i hg).vertices j
  · exact fun ω => actual_windowBall_symm _ _ _
  · exact fun ω => actual_windowBall_via _ _ _
  · intro ω i
    by_cases h : ω∈active
    · exact (hEnds ω h i).1
    · change pwHead (slot ω i)∈B ω []
      rw [show slot ω i=([],0) from if_neg h]
      exact (actual_windowBall_iff _ _ _ _ _).mpr ⟨.nil,by simp⟩
  · exact fun _ _ => Or.inl rfl
  · exact hEnds
  · intro R hR ω hw i
    exact (hPoint ω hw i).1.trans (hS.trans (Nat.cast_le.mpr hR))

end MakWindow
