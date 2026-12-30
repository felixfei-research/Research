import ASEP1DFiniteDependenceVariance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def gapShiftIndex (dir:Bool) (i:ℕ):ℤ:=if dir then (i:ℤ) else -(i:ℤ)-1
theorem gapShift_measurable (k:ℤ):Measurable (gapShift k):=measurable_pi_lambda _ fun j=>measurable_pi_apply (k+j)
theorem gapShiftMP (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ):
    MeasurePreserving (gapShift k) (gapIntegerMeasure ρ hρ hρ1) (gapIntegerMeasure ρ hρ hρ1):=⟨gapShift_measurable k,gapInteger_shift ρ hρ hρ1 k⟩
theorem gapShiftSupport_farDisjoint (V:Finset ℤ) (R:ℕ) (hV:∀z∈V,|z|≤(R:ℤ)) (dir:Bool) (i j:ℕ)
    (h:¬(j ≤ i+2*R ∧ i ≤ j+2*R)):
    Disjoint (gapShiftSupport (gapShiftIndex dir i) V) (gapShiftSupport (gapShiftIndex dir j) V):=by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hz
  obtain ⟨b,hb,he'⟩:=Finset.mem_image.mp hz'
  have hA:=abs_le.mp (hV a ha)
  have hB:=abs_le.mp (hV b hb)
  unfold gapShiftIndex at he he'
  cases dir <;> simp at he he' <;> push_neg at h <;> omega
theorem gapCylinder_shiftVariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:(ℤ→ℕ)→ℝ) (V:Finset ℤ) (hV:gapCylinderSupport V F) (hF:Measurable F)
    (C:ℝ) (hC:0≤C) (hB:∀g,|F g|≤C)
    (hMean:(∫g,F g∂gapIntegerMeasure ρ hρ hρ1)=0)
    (R:ℕ) (hR:∀z∈V,|z|≤(R:ℤ)) (dir:Bool) (n:ℕ):
    (∫g,(∑i∈Finset.range n,F (gapShift (gapShiftIndex dir i) g))^2∂gapIntegerMeasure ρ hρ hρ1)≤((4*R+1:ℕ):ℝ)*(n:ℝ)*C^2:=by
  let μ:=gapIntegerMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=by unfold μ gapIntegerMeasure;infer_instance
  let X:=fun i g=>F (gapShift (gapShiftIndex dir i) g)
  have hX(i:ℕ):Measurable (X i):=hF.comp (gapShift_measurable _)
  have hMX(i:ℕ):(∫g,X i g∂μ)=0:=by
    unfold X
    rw [←integral_map (gapShift_measurable _).aemeasurable hF.stronglyMeasurable.aestronglyMeasurable,(gapShiftMP ρ hρ hρ1 _).map_eq]
    exact hMean
  have hCross(i j:ℕ)(h:¬(j ≤ i+2*R ∧ i ≤ j+2*R)):(∫g,X i g*X j g∂μ)=0:=by
    have hFV(i:ℕ):gapCylinderSupport (gapShiftSupport (gapShiftIndex dir i) V) (X i):=gapCylinder_shiftSupport _ V F hV
    have H:=gapCylinder_disjointIndep ρ hρ hρ1 _ _ (gapShiftSupport_farDisjoint V R hR dir i j h) (X i) (X j) (hX i) (hX j) (hFV i) (hFV j)
    rw [indepFun_integral_mul_real μ _ _ (hX i) (hX j) H,hMX,hMX,mul_zero]
  have E:=finiteDependenceRange_variance μ X hX C hC (fun i a=>hB _) (2*R) hCross n
  change _≤_
  convert E using 1 <;> push_cast <;> ring
#print axioms gapShiftMP
#print axioms gapShiftSupport_farDisjoint
#print axioms gapCylinder_shiftVariance
end
end ASEP1D
