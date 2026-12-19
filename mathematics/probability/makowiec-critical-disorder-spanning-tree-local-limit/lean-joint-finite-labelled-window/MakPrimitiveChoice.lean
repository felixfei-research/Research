import MakJointEnvironment
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem option_selection_meas {I E : Type*} [Finite I] {A : Set Ω}
    (hA : MeasurableSet A) (s : Ω→Option (I↪E)) (p : Ω→I→E)
    (hin : ∀ ω∈A,∃ f,s ω=some f ∧ ∀ i,f i=p ω i)
    (hout : ∀ ω∉A,s ω=none) (hp : ∀ i j,MeasurableSet {ω | p ω i=j}) (f : Option (I↪E)) :
    MeasurableSet {ω | s ω=f} := by
  classical
  cases f with
  | none =>
    have he : {ω | s ω=none}=Aᶜ := by
      ext ω
      exact ⟨fun he ha => by obtain ⟨f,hf,_⟩ := hin ω ha; change s ω = none at he; rw [hf] at he; contradiction,hout ω⟩
    rw [he]; exact hA.compl
  | some f =>
    have he : {ω | s ω=some f}=A∩⋂ i : I,{ω | p ω i=f i} := by
      ext ω
      simp only [mem_inter_iff,mem_iInter,mem_setOf_eq]
      constructor
      · intro h
        have hω : ω∈A := by
          by_contra hn
          rw [hout ω hn] at h
          contradiction
        obtain ⟨g,hg,hp'⟩ := hin ω hω
        have hgf : g=f := Option.some.inj (hg.symm.trans h)
        exact ⟨hω,fun i => (hp' i).symm.trans (congrArg (fun g : I↪E => g i) hgf)⟩
      · rintro ⟨hω,hp'⟩
        obtain ⟨g,hg,hgp⟩ := hin ω hω
        have hgf : g=f := by ext i; exact (hgp i).trans (hp' i)
        exact hg.trans (congrArg some hgf)
    rw [he]; exact hA.inter (MeasurableSet.iInter fun i => hp i (f i))

theorem primitive_finite_choice_meas
    (μ : Measure Ω) (n : ℕ) (c : Ω→Sym2 (vertexAt n)→ℝ) (o : Ω→vertexAt n)
    (b : ℝ) (hb : 0≤b) (hX : ∀ ω e,0≤c ω e)
    (hc : ∀ e,Measurable (fun ω => c ω e)) (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (e : Ω→finiteRelabel n) (he : Measurable e) (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin)
    (Q : BondShape) (f : Option (FiberIndex Q↪Sym2 (vertexAt n))) :
    MeasurableSet {ω | (finitePhysicalFiber μ n c o b hb hX hc ho e he S r Rmin hS Q).choices ω=f} := by
  classical
  let W := finitePhysicalFiber μ n c o b hb hX hc ho e he S r Rmin hS Q
  let J ω := chartBondPairs (completeCostPatch (c ω) S r (o ω)) (e ω)
  have hj := finite_real_shape_hop n c o S r hc e he ho
  refine option_selection_meas (A:=W.active) ?_ W.choices W.slot W.choose_in W.choose_out ?_ f
  · exact hj (by trivial : @MeasurableSet BondShape ⊤ {Q})
  · intro i f
    change MeasurableSet {ω |
      completeFiberEdge (completeCostPatch (c ω) S r (o ω)) (e ω) (o ω) i.val=f}
    have hPair : MeasurableSet {ω | i.val∈J ω} :=
      hj (by trivial : @MeasurableSet BondShape ⊤ {q | i.val∈q})
    have hT : {ω | completeFiberEdge (completeCostPatch (c ω) S r (o ω)) (e ω) (o ω) i.val=f} =
        ({ω | i.val∈J ω} ∩
          {ω | s(finitePairPreimage (e ω) (o ω) i.val.1,finitePairPreimage (e ω) (o ω) i.val.2)=f}) ∪
          ({ω | i.val∈J ω}ᶜ ∩ {ω | s(o ω,o ω)=f}) := by
      ext ω
      simp only [mem_setOf_eq,Set.mem_union,mem_inter_iff,mem_compl_iff,completeFiberEdge,J]
      split_ifs <;> tauto
    rw [hT]
    exact ((hPair.inter (pair_event_meas _ _ (finite_preimage_meas n e he o ho i.val.1)
      (finite_preimage_meas n e he o ho i.val.2) (fun u v => s(u,v)=f)))).union
      (hPair.compl.inter (pair_event_meas o o ho ho (fun u v => s(u,v)=f)))

theorem primitive_pwit_choice_meas
    (μ : Measure Ω) (g : Ω→PWVertex→ℕ→ℝ) (b : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b*pwCost (g ω) (v,k))))
    (hb : 0≤b) (hX : ∀ ω f,0≤pwCost (g ω) f)
    (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin) (Q : BondShape) (f : Option (FiberIndex Q↪PWEdge)) :
    MeasurableSet {ω | (pwitPhysicalFiber μ g b arr hs hb hX hg S r Rmin hS Q).choices ω=f} := by
  classical
  let W := pwitPhysicalFiber μ g b arr hs hb hX hg S r Rmin hS Q
  have hA : MeasurableSet W.active := (pwit_real_shape_meas g arr S r hg)
    (by trivial : @MeasurableSet BondShape ⊤ {Q})
  refine option_selection_meas hA W.choices W.slot W.choose_in W.choose_out ?_ f
  intro i j
  have hslot (ω : Ω) : W.slot ω i = (if ω∈W.active then realPWITBond i.val else ([],0)) := by
    by_cases hh : ω∈W.active
    · simp only [if_pos hh]
      change (if _ then _ else _) = _
      exact if_pos hh
    · simp only [if_neg hh]
      change (if _ then _ else _) = _
      exact if_neg hh
  simp_rw [hslot]
  have he : {ω | (if ω∈W.active then realPWITBond i.val else ([],0))=j} =
      (W.active∩{ω : Ω | realPWITBond i.val=j}) ∪ (W.activeᶜ∩{ω : Ω | ([],0)=j}) := by
    ext ω
    simp only [mem_setOf_eq,Set.mem_union,mem_inter_iff,mem_compl_iff]
    split_ifs <;> tauto
  rw [he]
  exact (hA.inter (MeasurableSet.const _)).union (hA.compl.inter (MeasurableSet.const _))
end MakWindow
