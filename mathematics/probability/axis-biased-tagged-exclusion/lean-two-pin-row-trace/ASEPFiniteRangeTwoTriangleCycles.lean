import ASEPFiniteRangeSectorBoundedSubmodule
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeTwoCycleVertices (a:Site) (ha:a≠0):Fin 2↪Site where
  toFun := ![0,a]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

def asepFiniteRangeTwoCycleSuccessor:Fin 2≃Fin 2:=Equiv.swap 0 1

theorem asepFiniteRangeTwoCycleDirections (a:Site) (ha:a≠0):
    let v:=asepFiniteRangeTwoCycleVertices a ha
    let e:=asepFiniteRangeTwoCycleSuccessor
    v (e 0)-v 0=a∧v (e 1)-v 1= -a:=by
  change a-0=a∧0-a= -a
  simp

def asepFiniteRangeTriangleCycleVertices (a b:Site) (ha:a≠0) (hb:b≠0) (hab:a+b≠0):Fin 3↪Site where
  toFun := ![0,a,a+b]
  inj' := by
    have H:a≠a+b:=fun h=>hb (add_left_cancel (show a+b=a+0 by simpa using h.symm))
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [ha,ha.symm,hb,hb.symm,hab,hab.symm,H,H.symm] at h ⊢

def asepFiniteRangeTriangleCycleSuccessor:Fin 3≃Fin 3:=Equiv.swap 0 2 * Equiv.swap 0 1

theorem asepFiniteRangeTriangleCycleDirections (a b:Site) (ha:a≠0) (hb:b≠0) (hab:a+b≠0):
    let v:=asepFiniteRangeTriangleCycleVertices a b ha hb hab
    let e:=asepFiniteRangeTriangleCycleSuccessor
    v (e 0)-v 0=a∧v (e 1)-v 1=b∧v (e 2)-v 2= -(a+b):=by
  change a-0=a∧(a+b)-a=b∧0-(a+b)= -(a+b)
  constructor
  · simp
  constructor
  · abel
  · simp

#print axioms asepFiniteRangeTwoCycleDirections
#print axioms asepFiniteRangeTriangleCycleDirections
end
end ASEPTwoPin
