import ASEPFiniteRangeFinitePathEnergyComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeCayleyStep (A:Set Site) (x y:Site):Prop:=y-x∈A

abbrev asepFiniteRangeCayleyReach (A:Set Site):Site→Site→Prop:=Relation.ReflTransGen (asepFiniteRangeCayleyStep A)

theorem asepFiniteRangeCayleyReachTranslate (A:Set Site) {x y:Site}
    (h:asepFiniteRangeCayleyReach A x y) (z:Site):asepFiniteRangeCayleyReach A (x+z) (y+z):=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | @tail b c _ hb ih=>
    apply ih.tail
    change c+z-(b+z)∈A
    rwa [add_sub_add_right_eq_sub]

theorem asepFiniteRangeCayleyReachSymm (A:Set Site) (hA:∀z,-z∈A↔z∈A) {x y:Site}
    (h:asepFiniteRangeCayleyReach A x y):asepFiniteRangeCayleyReach A y x:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | @tail b c _ hb ih=>
    apply (Relation.ReflTransGen.single (r:=asepFiniteRangeCayleyStep A) (a:=c) (b:=b) ?_).trans ih
    change b-c∈A
    have he:-(c-b)=b-c:=neg_sub _ _
    rw [←he,hA]
    exact hb

def asepFiniteRangeCayleyReachSubgroup (A:Set Site) (hA:∀z,-z∈A↔z∈A):AddSubgroup Site where
  carrier:={z|asepFiniteRangeCayleyReach A 0 z}
  zero_mem':=Relation.ReflTransGen.refl
  add_mem':=by
    intro x y hx hy
    change asepFiniteRangeCayleyReach A 0 (x+y)
    have h:=asepFiniteRangeCayleyReachTranslate A hy x
    rw [zero_add,add_comm y x] at h
    exact hx.trans h
  neg_mem':=by
    intro x hx
    change asepFiniteRangeCayleyReach A 0 (-x)
    have h:=asepFiniteRangeCayleyReachTranslate A (asepFiniteRangeCayleyReachSymm A hA hx) (-x)
    simpa using h

theorem asepFiniteRangeCayleyConnected (A:Set Site) (hA:∀z,-z∈A↔z∈A)
    (hgen:AddSubgroup.closure A=⊤) (x y:Site):
    asepFiniteRangeCayleyReach A x y:=by
  let K:=asepFiniteRangeCayleyReachSubgroup A hA
  have hAK:A⊆K:=by
    intro z hz
    apply Relation.ReflTransGen.single
    change z-0∈A
    simpa using hz
  have hK:(⊤:AddSubgroup Site)≤K:=by
    rw [←hgen]
    exact (AddSubgroup.closure_le K).mpr hAK
  have h:asepFiniteRangeCayleyReach A 0 (y-x):=hK (AddSubgroup.mem_top _)
  have H:=asepFiniteRangeCayleyReachTranslate A h x
  simpa using H

#print axioms asepFiniteRangeCayleyReachTranslate
#print axioms asepFiniteRangeCayleyConnected
end
end ASEPTwoPin
