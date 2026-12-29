import ASEPFiniteRangeCayleyConnected
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangePuncturedStep (A:Set Site) (x y:Site):Prop:=x≠0∧y≠0∧asepFiniteRangeCayleyStep A x y

abbrev asepFiniteRangePuncturedReach (A:Set Site):Site→Site→Prop:=Relation.ReflTransGen (asepFiniteRangePuncturedStep A)

theorem asepFiniteRangePuncturedReachSymm (A:Set Site) (hA:∀z,-z∈A↔z∈A) {x y:Site}
    (h:asepFiniteRangePuncturedReach A x y):asepFiniteRangePuncturedReach A y x:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | @tail b c _ hb ih=>
    apply (Relation.ReflTransGen.single (r:=asepFiniteRangePuncturedStep A) (a:=c) (b:=b) ?_).trans ih
    refine ⟨hb.2.1,hb.1,?_⟩
    change b-c∈A
    rw [←neg_sub,hA]
    exact hb.2.2

theorem asepFiniteRangePuncturedNeighborDetour (A:Set Site) (hA:∀z,-z∈A↔z∈A)
    (h0:0∉A) (x y w:Site) (hx:x∈A) (hy:y∈A) (hw:w∈A) (h1:w≠-x) (h2:w≠-y):
    asepFiniteRangePuncturedReach A x y:=by
  have hx0:x≠0:=fun h=>h0 (h ▸ hx)
  have hy0:y≠0:=fun h=>h0 (h ▸ hy)
  have hw0:w≠0:=fun h=>h0 (h ▸ hw)
  have hxw:x+w≠0:=by
    intro H;apply h1
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using H)
  have hyw:y+w≠0:=by
    intro H;apply h2
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using H)
  have hX:asepFiniteRangePuncturedStep A x (x+w):=by
    refine ⟨hx0,hxw,?_⟩
    change x+w-x∈A
    simpa using hw
  have hY:asepFiniteRangePuncturedStep A (x+w) w:=by
    refine ⟨hxw,hw0,?_⟩
    change w-(x+w)∈A
    rw [show w-(x+w)=-x by abel,hA]
    exact hx
  have hZ:asepFiniteRangePuncturedStep A w (y+w):=by
    refine ⟨hw0,hyw,?_⟩
    change y+w-w∈A
    simpa using hy
  have hW:asepFiniteRangePuncturedStep A (y+w) y:=by
    refine ⟨hyw,hy0,?_⟩
    change y-(y+w)∈A
    rw [show y-(y+w)=-w by abel,hA]
    exact hw
  exact (((Relation.ReflTransGen.single hX).tail hY).tail hZ).tail hW

theorem asepFiniteRangePuncturedCayleyConnected (A:Set Site) (hA:∀z,-z∈A↔z∈A) (h0:0∉A)
    (hgen:AddSubgroup.closure A=⊤) (pivot:Site) (hp:pivot∈A)
    (hdet:∀x y,x∈A→y∈A→∃w∈A,w≠-x∧w≠-y)
    (x y:Site) (hx:x≠0) (hy:y≠0):
    asepFiniteRangePuncturedReach A x y:=by
  let T:=fun z:Site=>if z=0 then pivot else z
  have hT(z:Site):T z≠0:=by
    by_cases hz:z=0
    · simpa [T,hz] using (show pivot≠0 from fun h=>h0 (h ▸ hp))
    · simp [T,hz]
  have hEdge(a b:Site)(h:asepFiniteRangeCayleyStep A a b):asepFiniteRangePuncturedReach A (T a) (T b):=by
    by_cases ha:a=0 <;> by_cases hb:b=0
    · simp [T,ha,hb];exact Relation.ReflTransGen.refl
    · have hB:b∈A:=by simpa [asepFiniteRangeCayleyStep,ha] using h
      obtain ⟨w,hw,h1,h2⟩:=hdet pivot b hp hB
      simpa [T,ha,hb] using asepFiniteRangePuncturedNeighborDetour A hA h0 pivot b w hp hB hw h1 h2
    · have hB:a∈A:=by
        rw [←hA];simpa [asepFiniteRangeCayleyStep,hb] using h
      obtain ⟨w,hw,h1,h2⟩:=hdet a pivot hB hp
      simpa [T,ha,hb] using asepFiniteRangePuncturedNeighborDetour A hA h0 a pivot w hB hp hw h1 h2
    · have H:asepFiniteRangePuncturedStep A a b:=⟨ha,hb,h⟩
      exact Relation.ReflTransGen.single (by simpa [T,ha,hb] using H)
  have H:=asepFiniteRangeCayleyConnected A hA hgen x y
  have hMap0(a b:Site)(H0:asepFiniteRangeCayleyReach A a b):asepFiniteRangePuncturedReach A (T a) (T b):=by
    induction H0 with
    | refl=>exact Relation.ReflTransGen.refl
    | @tail b c _ hb ih=>exact ih.trans (hEdge b c hb)
  simpa [T,hx,hy] using hMap0 x y H

#print axioms asepFiniteRangePuncturedNeighborDetour
#print axioms asepFiniteRangePuncturedCayleyConnected
end
end ASEPTwoPin
