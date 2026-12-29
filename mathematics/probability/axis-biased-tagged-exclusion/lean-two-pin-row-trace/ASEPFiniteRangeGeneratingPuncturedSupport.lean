import ASEPFiniteRangePuncturedCayley
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeSymPositiveSupport (S:Finset Site) (p:Site→ℝ):Set Site:=
  {z| (z∈S∧0<p z)∨(-z∈S∧0<p (-z))}

theorem asepFiniteRangeGeneratingPuncturedSupport (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤)
    (x y:Site) (hx:x≠0) (hy:y≠0):
    asepFiniteRangePuncturedReach (asepFiniteRangeSymPositiveSupport S p) x y:=by
  let A:=asepFiniteRangeSymPositiveSupport S p
  have hA:∀z:Site,-z∈A↔z∈A:=by intro z; simp [A,asepFiniteRangeSymPositiveSupport,or_comm]
  have h0:0∉A:=by
    intro H
    have H':(0:Site)∈S∧0<p 0:=by simpa [A,asepFiniteRangeSymPositiveSupport] using H
    exact hS 0 H'.1 rfl
  have hgen':AddSubgroup.closure A=⊤:=by
    apply top_unique
    rw [←hgen]
    apply AddSubgroup.closure_mono
    intro z hz
    exact Or.inl hz
  obtain ⟨i,j,hi,hj,hd⟩:=asepFiniteRangeGeneratingSupportSpanning S hS p hp hpos hgen
  have hiA:i.val∈A:=Or.inl ⟨i.property,hi⟩
  have hjA:j.val∈A:=Or.inl ⟨j.property,hj⟩
  have hniA:-i.val∈A:=(hA _).mpr hiA
  have h1:i.val≠-i.val:=by
    intro H
    apply hS i.val i.property
    have H1:=congrArg Prod.fst H
    have H2:=congrArg Prod.snd H
    change i.val.1 = -i.val.1 at H1
    change i.val.2 = -i.val.2 at H2
    exact Prod.ext (by change i.val.1=0;omega) (by change i.val.2=0;omega)
  have h2:i.val≠j.val:=by
    intro H
    apply hd
    rw [←H]
    ring
  have h3:-i.val≠j.val:=by
    intro H
    apply hd
    rw [←H]
    change i.val.1 * (-i.val.2) - i.val.2 * (-i.val.1)=0
    ring
  have hdet:∀a b:Site,a∈A→b∈A→∃w∈A,w≠-a∧w≠-b:=by
    intro a b ha hb
    by_cases H1:i.val≠-a∧i.val≠-b
    · exact ⟨i.val,hiA,H1⟩
    by_cases H2:-i.val≠-a∧-i.val≠-b
    · exact ⟨-i.val,hniA,H2⟩
    refine ⟨j.val,hjA,?_⟩
    have HH1:i.val=-a∨i.val=-b:=by tauto
    have HH2:-i.val=-a∨-i.val=-b:=by tauto
    rcases HH1 with H1|H1 <;> rcases HH2 with H2|H2
    · exact False.elim (h1 (H1.trans H2.symm))
    · exact ⟨fun h=>h2 (H1.trans h.symm),fun h=>h3 (H2.trans h.symm)⟩
    · exact ⟨fun h=>h3 (H2.trans h.symm),fun h=>h2 (H1.trans h.symm)⟩
    · exact False.elim (h1 (H1.trans H2.symm))
  exact asepFiniteRangePuncturedCayleyConnected A hA h0 hgen' i.val hiA hdet x y hx hy

#print axioms asepFiniteRangeGeneratingPuncturedSupport
end
end ASEPTwoPin
