import ASEP1DLabLocalSwapTelescope
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labLocalPairPermutation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (a b i j x y:ℤ) (hi:i∈Finset.Icc a b) (hj:j∈Finset.Icc a b) (hx:x∈Finset.Icc a b) (hy:y∈Finset.Icc a b)
    (hij:i≠j) (hxy:x≠y):
    ∃e:ℤ≃ℤ,e i=x∧e j=y∧(∀z,z∈Finset.Icc a b↔e z∈Finset.Icc a b)∧
      linePermDistance ρ hρ hρ1 F e≤4*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z:=by
  let V:=Finset.Icc a b
  let e:=Equiv.swap i x
  let f:=Equiv.swap (e j) y
  have hE:e i=x:=Equiv.swap_apply_left _ _
  have hJ:e j∈V:=(labSwap_mem V i x hi hx j).mp hj
  have hNe:e i≠e j:=e.injective.ne hij
  have hxj:x≠e j:=by simpa only [hE] using hNe
  refine ⟨e.trans f,?_,?_,?_,?_⟩
  · rw [Equiv.trans_apply,hE]
    exact Equiv.swap_apply_of_ne_of_ne hxj hxy
  · exact Equiv.swap_apply_left _ _
  · intro z
    exact (labSwap_mem V i x hi hx z).trans (labSwap_mem V (e j) y hJ hy (e z))
  · change linePermDistance ρ hρ hρ1 F (f*e)≤_
    have h1:=labSwapDistance_interval ρ hρ hρ1 F a b i x hi hx
    have h2:=labSwapDistance_interval ρ hρ hρ1 F a b (e j) y hJ hy
    calc
      _≤linePermDistance ρ hρ hρ1 F f+linePermDistance ρ hρ hρ1 F e:=linePermDistance_mul ..
      _≤2*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z+2*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z:=add_le_add h2 h1
      _=_:=by ring
#print axioms labLocalPairPermutation
end
end ASEP1D
