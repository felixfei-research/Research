import ASEPActualDegreeOrbitCoordinates
open Finset BigOperators ENNReal MeasureTheory
namespace ASEPTwoPin
noncomputable section

def unpinnedRowMask (B:Finset Site) : Prop := ∃ p∈B,p.2∈({-1,0}:Finset ℤ)
def unpinnedRowMaskMass (n:ℕ) (g:Finset Site→ℂ) : ℝ≥0∞ := by
  classical
  exact ∑' B:Finset Site,if B.card=n ∧ unpinnedRowMask B then ENNReal.ofReal (‖g B‖^2) else 0

def orbitBandMass (n:ℕ) (δ:ℝ) (a:BottomDegreeCloud n→ℝ→ℂ) : ℝ≥0∞ :=
  ∑' A:BottomDegreeCloud n, ENNReal.ofReal (∫ t,‖a A t‖^2 ∂(normalizedBand δ))

theorem actualRowMaskOrbitTsum (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) :
    unpinnedRowMaskMass n g=
      ∑' A:BottomDegreeCloud n, ∑ k∈rowHitShifts A.val.val ({-1,0}:Finset ℤ), ENNReal.ofReal (‖g (verticalShiftCloud k A.val.val)‖^2) := by
  classical
  let f:Finset Site→ℝ≥0∞:=fun B=>if B.card=n ∧ unpinnedRowMask B then ENNReal.ofReal (‖g B‖^2) else 0
  have hsub:Function.support f⊆{B:Finset Site|B.card=n}:=by
    intro B hB
    by_contra he
    have hne:B.card≠n:=he
    exact hB (by simp [f,hne])
  unfold unpinnedRowMaskMass
  change (∑' B,f B)=_
  rw [←tsum_subtype_eq_of_support_subset hsub]
  change (∑' B:{B:Finset Site // B.card=n},f B.val)=_
  rw [actualCloudDegreeOrbitTsum n hn f]
  apply tsum_congr;intro A
  rw [tsum_eq_sum (s:=rowHitShifts A.val.val ({-1,0}:Finset ℤ))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hh:= (rowHitShift_iff _ _ _).mp hk
    have hc:(verticalShiftCloud k A.val.val).card=n:=(verticalShiftCloud_card _ _).trans A.property
    have hmask:unpinnedRowMask (verticalShiftCloud k A.val.val):=hh
    simp [f,hc,hmask]
  · intro k hk
    have hh:¬unpinnedRowMask (verticalShiftCloud k A.val.val):=fun h=>hk ((rowHitShift_iff _ _ _).mpr h)
    simp [f,hh]

theorem actualGlobalBandRowMask (n:ℕ) (hn:0<n) (δ:ℝ) (hd:0≤δ) (g:Finset Site→ℂ)
    (a:BottomDegreeCloud n→ℝ→ℂ)
    (ha:∀ A,MemLp (a A) 2 (normalizedBand δ))
    (hrep:∀ A k,g (verticalShiftCloud k A.val.val)=bandCoefficient (normalizedBand δ) (a A) k) :
    unpinnedRowMaskMass n g ≤ ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*orbitBandMass n δ a := by
  rw [actualRowMaskOrbitTsum n hn g]
  unfold orbitBandMass
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro A
  simp_rw [hrep]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [A.property] using actualNormalizedConveyorBandRowHitMass A.val.val δ hd (a A) (ha A)

#print axioms actualRowMaskOrbitTsum
#print axioms actualGlobalBandRowMask
end
end ASEPTwoPin
