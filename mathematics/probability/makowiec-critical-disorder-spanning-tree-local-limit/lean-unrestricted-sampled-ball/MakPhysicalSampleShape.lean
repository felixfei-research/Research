import MakRootChartDegreeLaw
open Set Filter Finset
namespace MakWindow
open WiredTransfer
variable {V : Type*} [DecidableEq V]

/-- All displayed marked bonds in the actual induced sampled ball, without
a cost cutoff. The underlying root is also part of the observation. -/
def physicalSampledShapeSet (G : V→V→Prop) (o : V) (e : V↪PWVertex) (r : ℕ) :
    Set (PWVertex×PWVertex) :=
  {z | ∃ a c,Near G o r a ∧ Near G o r c ∧ e a=z.1 ∧ e c=z.2 ∧
    G a c ∧ Encodable.encode z.1<Encodable.encode z.2}

noncomputable def physicalSampledShape (G : V→V→Prop) (o : V) (e : V↪PWVertex) (r : ℕ) :
    BondShape := by
  classical
  exact if h : (physicalSampledShapeSet G o e r).Finite then h.toFinset else ∅

theorem physical_sampled_shape_exact
    (A : CostPatch V) (e : V↪PWVertex) (o : V) (hO : e o=[]) (ho : o∈A.vertices)
    (r : ℕ) (G C : V→V→Prop)
    (hInside : ∀ j≤r,∀ a,Near C o j a→a∈A.vertices)
    (m : FiberIndex (chartBondPairs A e)→Bool)
    (hAdj : ∀ a∈A.vertices,∀ b∈A.vertices,
      markedChartAdj (chartBondPairs A e) m (e a) (e b) ↔ C a b)
    (hA : ∀ x y,C x y→A.adjacent x y)
    (hReach : ∀ x,Near G o r x ↔ Near C o r x)
    (hEdges : ∀ x,Near G o r x→∀ y,G x y↔C x y) :
    physicalSampledShape G o e r = markedInducedShape (chartBondPairs A e) m r := by
  classical
  have hV (z : PWVertex) : Near (markedChartAdj (chartBondPairs A e) m) [] r z ↔
      ∃ a,Near G o r a ∧ e a=z := by
    rw [←hO,chart_sampled_reach_identifies A e o ho r C hInside m hAdj]
    simp only [hReach]
  let Q := chartBondPairs A e
  let D := markedInducedShape Q m r
  have hExact (z : PWVertex×PWVertex) : z∈D ↔ z∈physicalSampledShapeSet G o e r := by
    constructor
    · intro hz
      obtain ⟨i,hi,hm,hx,hy⟩ := (marked_induced_shape_mem Q m r z).mp hz
      obtain ⟨a,ha,h₁⟩ := (hV z.1).mp hx
      obtain ⟨c,hc,h₂⟩ := (hV z.2).mp hy
      have ha' := hInside r le_rfl a ((hReach a).mp ha)
      have hc' := hInside r le_rfl c ((hReach c).mp hc)
      have hG : C a c := (hAdj a ha' c hc').mp ⟨i,hm,Or.inl (hi.trans (Prod.ext h₁ h₂).symm)⟩
      have he : z∈Q := hi ▸ i.property
      obtain ⟨_,_,_,_,_,_,_,hord⟩ := (chartBondPairs_mem A e z).mp he
      exact ⟨a,c,ha,hc,h₁,h₂,(hEdges a ha c).mpr hG,hord⟩
    · rintro ⟨a,c,ha,hc,h₁,h₂,hG,hord⟩
      have ha' := hInside r le_rfl a ((hReach a).mp ha)
      have hc' := hInside r le_rfl c ((hReach c).mp hc)
      have hC := (hEdges a ha c).mp hG
      have hQc : z∈Q := (chartBondPairs_mem A e z).mpr ⟨a,ha',c,hc',h₁,h₂,hA a c hC,hord⟩
      obtain ⟨i,hi,he|he⟩ := (hAdj a ha' c hc').mpr hC
      · have hij := Subtype.ext (he.trans (Prod.ext h₁ h₂)) (a2 := ⟨z,hQc⟩)
        exact (marked_induced_shape_mem Q m r z).mpr
          ⟨⟨z,hQc⟩,rfl,hij ▸ hi,(hV _).mpr ⟨a,ha,h₁⟩,(hV _).mpr ⟨c,hc,h₂⟩⟩
      · have hi' := i.property
        rw [he] at hi'
        obtain ⟨_,_,_,_,_,_,_,hrev⟩ := (chartBondPairs_mem A e _).mp hi'
        exact (not_lt_of_ge ((h₁.symm ▸ h₂.symm ▸ hord).le) hrev).elim
  have hs : (physicalSampledShapeSet G o e r).Finite := by
    have hSet : physicalSampledShapeSet G o e r=(D:Set (PWVertex×PWVertex)) := Set.ext fun z => (hExact z).symm
    rw [hSet]
    exact D.finite_toSet
  unfold physicalSampledShape
  rw [dif_pos hs]
  exact Finset.ext fun z => (hs.mem_toFinset).trans (hExact z).symm

end MakWindow
