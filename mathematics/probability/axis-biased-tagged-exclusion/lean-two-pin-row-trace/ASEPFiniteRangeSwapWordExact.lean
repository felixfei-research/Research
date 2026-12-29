import ASEPFiniteRangeGlobalBulkPhysicalFormComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeSwapWord (L:List (Site×Site)):Equiv.Perm Site:=
  (L.map (fun e=>Equiv.swap e.1 e.2)).prod

theorem asepFiniteRangeSwapWordExact {R:Site→Site→Prop} {x y:Site}
    (h:Relation.ReflTransGen R x y):
    ∃L:List (Site×Site),(∀e∈L,R e.1 e.2)∧asepFiniteRangeSwapWord L=Equiv.swap x y:=by
  induction h with
  | refl=>exact ⟨[],by simp,by simp [asepFiniteRangeSwapWord];rfl⟩
  | @tail b c _ hb ih=>
    obtain ⟨L,hL,HL⟩:=ih
    by_cases h1:x=b
    · exact ⟨[(b,c)],by intro e he;simpa using (show e=(b,c) from by simpa using he) ▸ hb,by simp [asepFiniteRangeSwapWord,h1]⟩
    by_cases h2:b=c
    · exact ⟨L,hL,by simpa [h2] using HL⟩
    by_cases h3:x=c
    · exact ⟨[],by simp,by simp [asepFiniteRangeSwapWord,h3];rfl⟩
    refine ⟨L++[(b,c)]++L,?_,?_⟩
    · intro e he
      simp only [List.mem_append,List.mem_singleton] at he
      rcases he with (h|rfl)|h
      · exact hL e h
      · exact hb
      · exact hL e h
    · unfold asepFiniteRangeSwapWord at *
      simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      rw [HL,actualSwapConjugation x b c h1 h2 h3]

theorem asepFiniteRangePuncturedSwapWordExact (S:Finset Site) (hS:∀z∈S,z≠0)
    (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤)
    (x y:Site) (hx:x≠0) (hy:y≠0):
    ∃L:List (Site×Site),(∀e∈L,asepFiniteRangePuncturedStep (asepFiniteRangeSymPositiveSupport S p) e.1 e.2)∧
      asepFiniteRangeSwapWord L=Equiv.swap x y:=
  asepFiniteRangeSwapWordExact (asepFiniteRangeGeneratingPuncturedSupport S hS p hp hpos hgen x y hx hy)

#print axioms asepFiniteRangeSwapWordExact
#print axioms asepFiniteRangePuncturedSwapWordExact
end
end ASEPTwoPin
