import ASEP1DLabGeneratingMovingBlockL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem actualHeightSpatial_differenceAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀x y:ℤ,∀t:NNReal,
      actualCenteredHeight S ρ p a y t-actualCenteredHeight S ρ p a x t=
        ρ*(y-x)-(labIntervalCount S a x y t:ℝ):=by
  filter_upwards [actualCurrentConservationAE S hS ρ hρ hρ1 p hp] with a h
  intro x y t
  have h1:=h 0 x t
  have h2:=h 0 y t
  have h3:=h x y t
  have h4:labIntervalCount S a 0 x 0+labIntervalCount S a x y 0=labIntervalCount S a 0 y 0:=orderedIntervalCount_add _ _ _ _
  have he:actualAnchoredCurrent S a y t-actualAnchoredCurrent S a x t= -labIntervalCount S a x y t:=by
    unfold actualAnchoredCurrent
    omega
  have he':(actualAnchoredCurrent S a y t:ℝ)-(actualAnchoredCurrent S a x t:ℝ)= -(labIntervalCount S a x y t:ℝ):=by exact_mod_cast he
  unfold actualCenteredHeight
  linarith
theorem orderedIntervalCount_of_le (ζ:ℤ→Bool) (x y:ℤ) (hxy:x≤y):
    orderedIntervalCount ζ x y=∑r∈Finset.Ioc x y,occupationInt ζ r:=by
  unfold orderedIntervalCount
  rw [min_eq_left hxy,max_eq_right hxy]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨h1,h2⟩:=Finset.mem_Ioc.mp hr
  unfold intervalCutWeight leftIndicator
  simp [h2,not_le.mpr h1]
theorem labHeightCenteredSum_of_le (ζ:ℤ→Bool) (ρ:ℝ) (x y:ℤ) (hxy:x≤y):
    ρ*(y-x)-(orderedIntervalCount ζ x y:ℝ)= -(∑r∈Finset.Ioc x y,labCenteredOcc ρ ζ r):=by
  have he(r:ℤ):(occupationInt ζ r:ℝ)=labOccReal ζ r:=by unfold occupationInt labOccReal;cases ζ r<;>norm_num
  rw [orderedIntervalCount_of_le ζ x y hxy]
  push_cast
  simp_rw [he]
  unfold labCenteredOcc
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Int.card_Ioc]
  have hN:0≤y-x:=sub_nonneg.mpr hxy
  rw [show ((y-x).toNat:ℝ)=(y:ℝ)-(x:ℝ) by exact_mod_cast (Int.toNat_of_nonneg hN)]
  ring
theorem actualHeightSpatial_sumAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀x y:ℤ,x≤y→∀t:NNReal,
      actualCenteredHeight S ρ p a y t-actualCenteredHeight S ρ p a x t=
        -(∑r∈Finset.Ioc x y,labCenteredOcc ρ (actualLabOccupation S a t) r):=by
  filter_upwards [actualHeightSpatial_differenceAE S hS ρ hρ hρ1 p hp] with a h
  intro x y hxy t
  rw [h x y t]
  exact labHeightCenteredSum_of_le _ ρ x y hxy
#print axioms actualHeightSpatial_differenceAE
#print axioms orderedIntervalCount_of_le
#print axioms labHeightCenteredSum_of_le
#print axioms actualHeightSpatial_sumAE
end
end ASEP1D
