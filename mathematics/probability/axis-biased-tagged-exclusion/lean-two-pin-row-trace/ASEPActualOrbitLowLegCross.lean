import ASEPActualNormalizedBandMeasure
open Finset BigOperators ENNReal MeasureTheory
namespace ASEPTwoPin
noncomputable section

def orbitGradient (B:Finset Site) (f:Finset Site→ℂ) (k:ℤ) : ℂ :=
  f (successorCloud (verticalShiftCloud k B))-f (verticalShiftCloud k B)

def orbitLowCross (B:Finset Site) (f:Finset Site→ℂ) (δ:ℝ) (a:ℝ→ℂ) : ℂ :=
  ∑ k∈rowHitShifts B ({-1,0}:Finset ℤ),star (bandCoefficient (normalizedBand δ) a k)*orbitGradient B f k

theorem actualOrbitCrossRestrict (B:Finset Site) (f:Finset Site→ℂ) (δ:ℝ) (a:ℝ→ℂ)
    (T:Finset ℤ) (h:rowHitShifts B ({-1,0}:Finset ℤ)⊆T) :
    (∑ k∈T,star (bandCoefficient (normalizedBand δ) a k)*orbitGradient B f k)=orbitLowCross B f δ a:=by
  unfold orbitLowCross
  symm
  apply Finset.sum_subset h
  intro k _ hk
  have hz:orbitGradient B f k=0:=actualConveyorOrbitSupport B f k hk
  simp [hz]

theorem actualOrbitLowLegCross (B:Finset Site) (f:Finset Site→ℂ) (δ:ℝ) (hd:0≤δ)
    (a:ℝ→ℂ) (ha:MemLp a 2 (normalizedBand δ)) :
    ‖orbitLowCross B f δ a‖^2≤
     (2*(B.card:ℝ)*(δ/Real.pi)*(∫ t,‖a t‖^2 ∂(normalizedBand δ)))*
     (∑ k∈rowHitShifts B ({-1,0}:Finset ℤ),‖orbitGradient B f k‖^2) := by
  let S:=rowHitShifts B ({-1,0}:Finset ℤ)
  have hh:=norm_sum_le S (fun k=>star (bandCoefficient (normalizedBand δ) a k)*orbitGradient B f k)
  simp only [norm_mul,norm_star] at hh
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq S (fun k=>‖bandCoefficient (normalizedBand δ) a k‖) (fun k=>‖orbitGradient B f k‖)
  have hs : ‖orbitLowCross B f δ a‖^2≤(∑ k∈S,‖bandCoefficient (normalizedBand δ) a k‖^2)*(∑ k∈S,‖orbitGradient B f k‖^2) :=
    ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh).trans hcs
  exact hs.trans (mul_le_mul_of_nonneg_right (actualNormalizedConveyorBandRowHitMass B δ hd a ha) (Finset.sum_nonneg fun _ _=>sq_nonneg _))

#print axioms actualOrbitCrossRestrict
#print axioms actualOrbitLowLegCross
end
end ASEPTwoPin
