import GarrigueWeightedL2Operator

noncomputable section
open scoped ENNReal
open MeasureTheory Filter Set Topology
namespace GarrigueFull
variable {X V:Type*} [MeasurableSpace X] {μ:Measure X}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
local notation "L" => Lp ℂ 2 μ

def weightedRootOn (W:X→ℝ≥0∞) (J:V→L[ℂ] L)
    (h:∀ z,MemLp (fun x=>potentialWeightRoot W x • J z x) 2 μ) (z:V) : L :=
  (h z).toLp _

theorem weightedRootOn_ae (W:X→ℝ≥0∞) (J:V→L[ℂ] L) (h:∀ z,MemLp (fun x=>potentialWeightRoot W x • J z x) 2 μ)
    (z:V) : (weightedRootOn W J h z:X→ℂ)=ᵐ[μ] (fun x=>potentialWeightRoot W x • J z x) :=
  (h z).coeFn_toLp

def weightedRootOnLinear (W:X→ℝ≥0∞) (J:V→L[ℂ] L)
    (h:∀ z,MemLp (fun x=>potentialWeightRoot W x • J z x) 2 μ) : V→ₗ[ℂ] L where
  toFun:=weightedRootOn W J h
  map_add':=by
    intro z q
    apply Lp.ext
    filter_upwards [weightedRootOn_ae W J h (z+q),weightedRootOn_ae W J h z,
      weightedRootOn_ae W J h q,Lp.coeFn_add (weightedRootOn W J h z) (weightedRootOn W J h q),
      Lp.coeFn_add (J z) (J q)] with x hx hz hq ha hb
    change weightedRootOn W J h (z+q) x=(weightedRootOn W J h z+weightedRootOn W J h q) x
    rw [hx,ha,Pi.add_apply,hz,hq,map_add,hb,Pi.add_apply,smul_add]
  map_smul':=by
    intro a z
    apply Lp.ext
    filter_upwards [weightedRootOn_ae W J h (a•z),weightedRootOn_ae W J h z,
      Lp.coeFn_smul a (weightedRootOn W J h z),Lp.coeFn_smul a (J z)] with x hx hz ha hb
    change weightedRootOn W J h (a•z) x=(a•weightedRootOn W J h z) x
    rw [hx,ha,Pi.smul_apply,hz,map_smul,hb,Pi.smul_apply,smul_comm]

#print axioms weightedRootOn_ae
#print axioms weightedRootOnLinear
end GarrigueFull
