import ASEP1DInitialBernoulliFourth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
def initialRayBlockSet (positive:Bool) (l r:ℕ):Finset ℤ:=(Finset.Ico l r).map (initialRayIndex positive)
def initialRayBlock (ρ:ℝ) (positive:Bool) (l r:ℕ) (η:ℤ→Bool):ℝ:=
  ∑x∈initialRayBlockSet positive l r,labCenteredOcc ρ η x
theorem initialRayBlock_measurable (ρ:ℝ) (positive:Bool) (l r:ℕ):Measurable (initialRayBlock ρ positive l r):=initialCenteredSum_measurable ρ _
theorem initialRayBlock_support (ρ:ℝ) (positive:Bool) (l r:ℕ):
    orderCylinderSupport (initialRayBlockSet positive l r) (initialRayBlock ρ positive l r):=by
  intro η ξ h
  unfold initialRayBlock
  apply Finset.sum_congr rfl
  intro x hx
  unfold labCenteredOcc labOccReal
  rw [h x hx]
theorem initialRayBlock_card (positive:Bool) (l r:ℕ):(initialRayBlockSet positive l r).card=r-l:=by simp [initialRayBlockSet,Nat.card_Ico]
theorem initialRayBlock_memLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (l r:ℕ):
    MemLp (initialRayBlock ρ positive l r) 4 (palmMeasure ρ hρ hρ1):=by
  apply MemLp.of_bound (initialRayBlock_measurable ρ positive l r).stronglyMeasurable.aestronglyMeasurable ((r-l:ℕ):ℝ)
  exact Eventually.of_forall fun η=>by
    unfold initialRayBlock
    simpa [Real.norm_eq_abs,initialRayBlock_card] using initialCenteredSum_bound ρ hρ hρ1 (initialRayBlockSet positive l r) η
theorem initialRayBlock_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (l r:ℕ):
    (∫η,initialRayBlock ρ positive l r η∂palmMeasure ρ hρ hρ1)=0:=initialCenteredSum_mean ρ hρ hρ1 _
theorem initialRayBlock_fourth (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (l r:ℕ):
    (∫η,(initialRayBlock ρ positive l r η)^4∂palmMeasure ρ hρ hρ1)≤3*((r-l:ℕ):ℝ)^2:=by
  simpa [initialRayBlock,initialRayBlock_card] using initialCenteredSum_fourth ρ hρ hρ1 (initialRayBlockSet positive l r)
theorem initialRayBlock_add (ρ:ℝ) (positive:Bool) (l r s:ℕ) (hlr:l≤r) (hrs:r≤s) (η:ℤ→Bool):
    initialRayBlock ρ positive l r η+initialRayBlock ρ positive r s η=initialRayBlock ρ positive l s η:=by
  unfold initialRayBlock initialRayBlockSet
  simp_rw [Finset.sum_map,Finset.sum_Ico_eq_sub _ hlr,Finset.sum_Ico_eq_sub _ hrs,Finset.sum_Ico_eq_sub _ (hlr.trans hrs)]
  ring
theorem initialRayBlockSet_disjoint (positive:Bool) (l r s:ℕ):
    Disjoint (initialRayBlockSet positive l r) (initialRayBlockSet positive r s):=by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  obtain ⟨j,hj,he⟩:=Finset.mem_map.mp hy
  have he':j=i:=(initialRayIndex positive).injective he
  subst j
  rw [Finset.mem_Ico] at hi hj
  omega
theorem initialRaySum_difference (ρ:ℝ) (η:ℤ→Bool) (positive:Bool) (l r:ℕ) (hlr:l≤r):
    initialRaySum ρ η positive r-initialRaySum ρ η positive l=
    (if positive then -1 else 1)*initialRayBlock ρ positive l r η:=by
  unfold initialRaySum initialRayBlock initialRayBlockSet
  rw [Finset.sum_map,Finset.sum_Ico_eq_sub _ hlr]
  ring
#print axioms initialRayBlock_measurable
#print axioms initialRayBlock_support
#print axioms initialRayBlock_card
#print axioms initialRayBlock_memLp
#print axioms initialRayBlock_mean
#print axioms initialRayBlock_fourth
#print axioms initialRayBlock_add
#print axioms initialRayBlockSet_disjoint
#print axioms initialRaySum_difference
end
end ASEP1D
