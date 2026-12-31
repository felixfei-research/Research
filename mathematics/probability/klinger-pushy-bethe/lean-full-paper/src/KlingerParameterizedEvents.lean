import KlingerParameterizedWalk
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b : ℕ} {σ : Type*} [MeasurableSpace σ]
def parameterEscape (W : σ→Set Address) (c : WalkConvention) :
    Set (σ×WalkerField b) :=
  {ω | walkEscapes b (W ω.1) c [] ω.2}

theorem parameterEscape_measurable (W : σ→Set Address) (hW:∀ y,MeasurableSet {ω | y∈W ω}) (c : WalkConvention) :
    MeasurableSet (parameterEscape (b:=b) W c) := by
  have he : parameterEscape (b:=b) W c=⋂ L : ℕ,⋃ T : ℕ,⋂ n : ℕ,if T≤n then
      ⋃ x : Address,if L≤x.length then {ω | parameterWalker W c n ω=x} else ∅ else univ := by
    ext ω
    simp only [parameterEscape,walkEscapes,mem_setOf_eq,mem_iInter,mem_iUnion,eventually_atTop]
    constructor
    · intro h L
      obtain ⟨T,hT⟩:=h L
      refine ⟨T,fun n=>?_⟩
      split_ifs with hn
      · rw [mem_iUnion]; refine ⟨parameterWalker W c n ω,?_⟩
        rw [if_pos (show L≤(parameterWalker W c n ω).length from hT n hn)]; rfl
      · trivial
    · intro h L
      obtain ⟨T,hT⟩:=h L
      refine ⟨T,fun n hn=>?_⟩
      specialize hT n
      rw [if_pos hn] at hT
      rw [mem_iUnion] at hT
      obtain ⟨x,hx⟩:=hT
      split_ifs at hx with hL
      · change parameterWalker W c n ω=x at hx
        change L≤(parameterWalker W c n ω).length
        rwa [hx]
      · exact False.elim hx
  rw [he]
  exact MeasurableSet.iInter fun L=>MeasurableSet.iUnion fun T=>MeasurableSet.iInter fun n=>by
    split_ifs
    · exact MeasurableSet.iUnion fun x=>by split_ifs; exact parameter_walker_measurable W hW c n x; exact MeasurableSet.empty
    · exact MeasurableSet.univ

def parameterRange (W : σ→Set Address) (c : WalkConvention) (ω : σ×WalkerField b) : Set Address :=
  range (fun n=>parameterWalker W c n ω)

def parameterFiniteRangeSize (W : σ→Set Address) (c : WalkConvention) (m : ℕ) :
    Set (σ×WalkerField b) := {ω | ∃ S : Finset Address,S.card=m+1 ∧ parameterRange W c ω=↑S}

theorem parameterRangeEq_measurable (W : σ→Set Address) (hW:∀ y,MeasurableSet {ω | y∈W ω}) (c : WalkConvention) (S : Finset Address) :
    MeasurableSet {ω : σ×WalkerField b | parameterRange W c ω=↑S} := by
  have he : {ω : σ×WalkerField b | parameterRange W c ω=↑S} =
      ⋂ x : Address, if x∈S then (⋃ n : ℕ,{ω | parameterWalker W c n ω=x})
        else (⋃ n : ℕ,{ω | parameterWalker W c n ω=x})ᶜ := by
    ext ω
    simp only [mem_iInter,mem_setOf_eq]
    constructor
    · intro h x
      have hh := Set.ext_iff.mp h x
      simp only [parameterRange,mem_range,Finset.mem_coe] at hh
      split_ifs with hx
      · rw [mem_iUnion]; exact hh.mpr hx
      · rw [mem_compl_iff,mem_iUnion]; exact fun h=>hx (hh.mp h)
    · intro h
      ext x
      simp only [parameterRange,mem_range,Finset.mem_coe]
      specialize h x
      split_ifs at h with hx
      · exact ⟨fun _=>hx,fun _=>by rw [mem_iUnion] at h; exact h⟩
      · refine ⟨fun hh=>False.elim (h (mem_iUnion.mpr hh)),fun hh=>False.elim (hx hh)⟩
  rw [he]
  apply MeasurableSet.iInter
  intro x
  split_ifs
  · exact MeasurableSet.iUnion fun n=>parameter_walker_measurable W hW c n x
  · exact (MeasurableSet.iUnion fun n=>parameter_walker_measurable W hW c n x).compl

theorem parameterFiniteRangeSize_measurable (W : σ→Set Address) (hW:∀ y,MeasurableSet {ω | y∈W ω}) (c : WalkConvention) (m : ℕ) :
    MeasurableSet (parameterFiniteRangeSize (b:=b) W c m) := by
  have he : parameterFiniteRangeSize (b:=b) W c m=⋃ S : Finset Address,if S.card=m+1 then
      {ω | parameterRange W c ω=↑S} else ∅ := by
    ext ω
    simp only [parameterFiniteRangeSize,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨S,hc,he⟩; refine ⟨S,?_⟩; rw [if_pos hc]; exact he
    · rintro ⟨S,hS⟩
      split_ifs at hS with h
      · exact ⟨S,h,hS⟩
      · exact False.elim hS
  rw [he]
  exact MeasurableSet.iUnion fun S=>by split_ifs; exact parameterRangeEq_measurable W hW c S; exact MeasurableSet.empty

#print axioms parameterEscape_measurable
#print axioms parameterFiniteRangeSize_measurable
end PushyBethe
