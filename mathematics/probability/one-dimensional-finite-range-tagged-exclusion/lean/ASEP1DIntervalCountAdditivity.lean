import ASEP1DActualCurrentConservation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
theorem orderedIntervalCount_expand (ζ:ℤ→Bool) (x y:ℤ) (V:Finset ℤ)
    (h:Finset.Ioc (min x y) (max x y)⊆V):
    orderedIntervalCount ζ x y=∑r∈V,intervalCutWeight x y r*occupationInt ζ r:=by
  unfold orderedIntervalCount
  apply Finset.sum_subset h
  intro r hr hn
  rw [intervalCutWeight_outside x y r hn,zero_mul]
theorem orderedIntervalCount_add (ζ:ℤ→Bool) (x y z:ℤ):
    orderedIntervalCount ζ x y+orderedIntervalCount ζ y z=orderedIntervalCount ζ x z:=by
  let V:Finset ℤ:=Finset.Ioc (min x (min y z)) (max x (max y z))
  have hxy:Finset.Ioc (min x y) (max x y)⊆V:=by
    intro r hr
    simp only [V,Finset.mem_Ioc] at *
    omega
  have hyz:Finset.Ioc (min y z) (max y z)⊆V:=by
    intro r hr
    simp only [V,Finset.mem_Ioc] at *
    omega
  have hxz:Finset.Ioc (min x z) (max x z)⊆V:=by
    intro r hr
    simp only [V,Finset.mem_Ioc] at *
    omega
  rw [orderedIntervalCount_expand ζ x y V hxy,orderedIntervalCount_expand ζ y z V hyz,orderedIntervalCount_expand ζ x z V hxz,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold intervalCutWeight
  ring
theorem orderedIntervalCount_sub (ζ:ℤ→Bool) (x y z:ℤ):
    orderedIntervalCount ζ x z-orderedIntervalCount ζ x y=orderedIntervalCount ζ y z:=by
  rw [←orderedIntervalCount_add ζ x y z];ring
#print axioms orderedIntervalCount_expand
#print axioms orderedIntervalCount_add
#print axioms orderedIntervalCount_sub
end
end ASEP1D
