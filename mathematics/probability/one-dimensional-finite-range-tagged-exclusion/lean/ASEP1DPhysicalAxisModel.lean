import ASEP1DPhysicalAllTimeCovariance
import ASEP1DActualPhysicalGridTight
import ASEPFiniteRangeGeneratingSupportPhysicalJ1BL
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem embeddedRateMean_zero (S:Finset ℤ) (p:ℤ→ℝ):
    asepFiniteRangeRateMean (embeddedSupport S) (embeddedRate p) 0=meanJump S p:=by
  unfold asepFiniteRangeRateMean meanJump embeddedSupport
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z hz
  simp [lineEmbedding,lineSite,embeddedRate,actualPalmSiteAxis,mul_comm]
theorem embeddedRateMean_one (S:Finset ℤ) (p:ℤ→ℝ):
    asepFiniteRangeRateMean (embeddedSupport S) (embeddedRate p) 1=0:=by
  unfold asepFiniteRangeRateMean embeddedSupport
  rw [Finset.sum_map]
  apply Finset.sum_eq_zero
  intro z hz
  simp [lineEmbedding,lineSite,embeddedRate,actualPalmSiteAxis]
theorem embeddedAxisDisplacement_zero (S:Finset ℤ) (t:NNReal) (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    asepFiniteRangeMarkedAxisDisplacement (embeddedSupport S) 0 t ω=(tagPosition S ω t:ℝ):=by
  rw [tagPosition_realCountSum]
  simp [asepFiniteRangeMarkedAxisDisplacement,actualPalmSiteAxis]
theorem embeddedAxisDisplacement_one (S:Finset ℤ) (t:NNReal) (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    asepFiniteRangeMarkedAxisDisplacement (embeddedSupport S) 1 t ω=0:=by
  unfold asepFiniteRangeMarkedAxisDisplacement
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨x,hx,hEq⟩:=Finset.mem_map.mp z.property
  have h2:z.val.2=0:=by rw [←hEq];rfl
  simp [actualPalmSiteAxis,h2]
theorem embeddedCenteredAxis_zero (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (t:NNReal) (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    asepFiniteRangeMarkedCenteredAxisDisplacement (embeddedSupport S) ρ (embeddedRate p) 0 t ω=(tagPosition S ω t:ℝ)-(t:ℝ)*taggedVelocity S ρ p:=by
  rw [asepFiniteRangeMarkedCenteredAxisDisplacement,embeddedAxisDisplacement_zero,embeddedRateMean_zero]
  unfold taggedVelocity
  ring
theorem embeddedCenteredAxis_scale (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (p:ℤ→ℝ) (t:NNReal) (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    asepFiniteRangeMarkedCenteredAxisDisplacement (embeddedSupport S) ρ (embeddedRate p) 0 t ω=ρ⁻¹*actualPhysicalCentered S ρ p ω t:=by
  rw [embeddedCenteredAxis_zero]
  unfold actualPhysicalCentered
  field_simp[hρ.ne']
  <;> ring
theorem embeddedCenteredAxis_one (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (t:NNReal) (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    asepFiniteRangeMarkedCenteredAxisDisplacement (embeddedSupport S) ρ (embeddedRate p) 1 t ω=0:=by
  rw [asepFiniteRangeMarkedCenteredAxisDisplacement,embeddedAxisDisplacement_one,embeddedRateMean_one];ring
theorem genericGridTight_scale {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:NNReal→Ω→ℝ)
    (hX:asepAllHorizonGridTight μ X) (c:ℝ) (hc:0<c):
    asepAllHorizonGridTight μ (fun t ω=>c*X t ω):=by
  intro ε he ζ hz
  obtain ⟨m,hm,H⟩:=hX (ε/c) (div_pos he hc) ζ hz
  refine ⟨m,hm,?_⟩
  intro n hn
  filter_upwards [H n hn] with T hT
  apply (measure_mono ?_).trans hT
  rintro ω ⟨j,t,ht,hh⟩
  refine ⟨j,t,ht,?_⟩
  rw [←mul_sub,abs_mul,abs_of_nonneg hc.le] at hh
  apply (mul_lt_mul_left hc).mp
  rw [←mul_assoc,show c*(ε/c)=ε by field_simp [hc.ne']]
  exact hh
theorem genericGridTight_zero {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω):
    asepAllHorizonGridTight μ (fun _ _=>0):=by
  intro ε he ζ hz
  refine ⟨1,by decide,?_⟩
  intro m hm
  apply Eventually.of_forall
  intro T
  have H:actualPalmScaledGridModulusEvent (fun _ (_:Ω)=>(0:ℝ)) T m ε=∅:=by
    ext ω
    constructor
    · rintro ⟨j,t,ht,hh⟩
      simp at hh
      exact False.elim (not_lt_of_ge (by positivity:0≤ε*Real.sqrt (T:ℝ)) hh)
    · simp
  rw [H,measure_empty];exact zero_le _
theorem embeddedCenteredAxis_gridTight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0) (k:Fin 2):
    asepAllHorizonGridTight (pathLaw S ρ hρ hρ1 p hp) (asepFiniteRangeMarkedCenteredAxisDisplacement (embeddedSupport S) ρ (embeddedRate p) k):=by
  fin_cases k
  · have H:=genericGridTight_scale _ _ (actualPhysical_gridTight ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm) ρ⁻¹ (inv_pos.mpr hρ)
    convert H using 1
    ext t ω
    exact embeddedCenteredAxis_scale S ρ hρ p t ω
  · convert genericGridTight_zero (pathLaw S ρ hρ hρ1 p hp) using 1
    ext t ω
    exact embeddedCenteredAxis_one S ρ p t ω
#print axioms embeddedRateMean_zero
#print axioms embeddedRateMean_one
#print axioms embeddedAxisDisplacement_zero
#print axioms embeddedAxisDisplacement_one
#print axioms embeddedCenteredAxis_zero
#print axioms embeddedCenteredAxis_scale
#print axioms embeddedCenteredAxis_one
#print axioms genericGridTight_scale
#print axioms genericGridTight_zero
#print axioms embeddedCenteredAxis_gridTight
end
end ASEP1D
