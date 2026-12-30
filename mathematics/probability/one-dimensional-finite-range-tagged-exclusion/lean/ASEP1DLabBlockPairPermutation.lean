import ASEP1DLabBlockQuadratic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labSwap_mem (V:Finset ℤ) (i j:ℤ) (hi:i∈V) (hj:j∈V) (x:ℤ):
    x∈V↔Equiv.swap i j x∈V:=by
  by_cases hx:x=i
  · subst x;simpa using (show i∈V↔j∈V from iff_of_true hi hj)
  · by_cases hy:x=j
    · subst x;simpa using (show j∈V↔i∈V from iff_of_true hj hi)
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
theorem labBlockPairPermutation (V:Finset ℤ) (i j x y:ℤ) (hi:i∈V) (hj:j∈V) (hx:x∈V) (hy:y∈V) (hij:i≠j) (hxy:x≠y):
    ∃e:ℤ≃ℤ,e i=x∧e j=y∧∀a,a∈V↔e a∈V:=by
  let e:=Equiv.swap i x
  let f:=Equiv.swap (e j) y
  have hE:e i=x:=Equiv.swap_apply_left _ _
  have hJ:e j∈V:=(labSwap_mem V i x hi hx j).mp hj
  have hNe:e i≠e j:=e.injective.ne hij
  have hxj:x≠e j:=by simpa only [hE] using hNe
  refine ⟨e.trans f,?_,?_,?_⟩
  · rw [Equiv.trans_apply,hE]
    exact Equiv.swap_apply_of_ne_of_ne hxj hxy
  · exact Equiv.swap_apply_left _ _
  · intro a
    exact (labSwap_mem V i x hi hx a).trans (labSwap_mem V (e j) y hJ hy (e a))
theorem labBlockCount_perm (V:Finset ℤ) (e:ℤ≃ℤ) (he:∀x,x∈V↔e x∈V) (η:ℤ→Bool):
    labBlockCountReal V (η∘e)=labBlockCountReal V η:=by
  unfold labBlockCountReal
  exact Finset.sum_equiv e he (fun i hi=>rfl)
theorem labCenteredOcc_perm (ρ:ℝ) (η:ℤ→Bool) (e:ℤ≃ℤ) (x:ℤ):
    labCenteredOcc ρ (η∘e) x=labCenteredOcc ρ η (e x):=rfl
theorem labCenteredOcc_measurable (ρ:ℝ) (x:ℤ):Measurable (fun η:ℤ→Bool=>labCenteredOcc ρ η x):=
  (labOccReal_measurable x).sub measurable_const
theorem labBlockCount_measurable (V:Finset ℤ):Measurable (labBlockCountReal V):=by
  unfold labBlockCountReal
  exact Finset.measurable_sum _ fun x _=>labOccReal_measurable x
#print axioms labSwap_mem
#print axioms labBlockPairPermutation
#print axioms labBlockCount_perm
#print axioms labCenteredOcc_perm
#print axioms labCenteredOcc_measurable
#print axioms labBlockCount_measurable
end
end ASEP1D
