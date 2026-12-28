import ASEPActualProjectedRowOrbitBound
import ASEPActualGlobalBandRowMass
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

def physicalOrbitSeq (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (A:BottomDegreeCloud n):OrbitSeq:=
  ⟨fun k=>g (verticalShiftCloud k A.val.val),memℓp_gen (by
    have h:= hg.comp_injective (fun j k he=>actualVerticalOrbitFreeness A.val.val A.val.property.choose j k he)
    simpa [Function.comp_def] using h)⟩

def actualCloudMomentumProjection (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) : ℂ := by
  classical
  exact if h:B.card=n then
    let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [h];exact hn)⟩,h⟩
    let q:=degreeCoords n C
    actualOrbitMomentumProjection δ (physicalOrbitSeq n g hg q.1) q.2
  else 0

theorem actualCloudProjection_orbit (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (A:BottomDegreeCloud n) (k:ℤ):
    actualCloudMomentumProjection n hn δ g hg (verticalShiftCloud k A.val.val)=
      actualOrbitMomentumProjection δ (physicalOrbitSeq n g hg A) k:=by
  unfold actualCloudMomentumProjection
  have hc:(verticalShiftCloud k A.val.val).card=n:=(verticalShiftCloud_card _ _).trans A.property
  rw [dif_pos hc]
  change actualOrbitMomentumProjection δ (physicalOrbitSeq n g hg (degreeCoords n (degreeAssemble n (A,k))).1) (degreeCoords n (degreeAssemble n (A,k))).2=_
  rw [degreeCoords_assemble]

def homogeneousSqMass (n:ℕ) (g:Finset Site→ℂ) : ℝ≥0∞ :=
  ∑' B:Finset Site,if B.card=n then ENNReal.ofReal (‖g B‖^2) else 0

theorem homogeneousSqMass_orbit (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) :
    homogeneousSqMass n g=
      ∑' A:BottomDegreeCloud n,∑' k:ℤ,ENNReal.ofReal (‖g (verticalShiftCloud k A.val.val)‖^2):=by
  let f:Finset Site→ℝ≥0∞:=fun B=>if B.card=n then ENNReal.ofReal (‖g B‖^2) else 0
  have hsub:Function.support f⊆{B:Finset Site|B.card=n}:=by
    intro B hB
    by_contra he
    have hh:B.card≠n:=he
    exact hB (by simp [f,hh])
  unfold homogeneousSqMass
  change (∑' B,f B)=_
  rw [←tsum_subtype_eq_of_support_subset hsub]
  change (∑' B:{B:Finset Site // B.card=n},f B.val)=_
  rw [actualCloudDegreeOrbitTsum n hn f]
  apply tsum_congr;intro A;apply tsum_congr;intro k
  simp [f,verticalShiftCloud_card,A.property]

theorem actualGlobalProjectedRowMask (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    unpinnedRowMaskMass n (actualCloudMomentumProjection n hn δ g hg) ≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*homogeneousSqMass n g :=by
  rw [actualRowMaskOrbitTsum n hn,homogeneousSqMass_orbit n hn,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro A
  simp_rw [actualCloudProjection_orbit n hn δ g hg]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  have hs : Summable (fun k:ℤ=>‖g (verticalShiftCloud k A.val.val)‖^2):= hg.comp_injective
    (fun j k he=>actualVerticalOrbitFreeness A.val.val A.val.property.choose j k he)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [A.property,physicalOrbitSeq] using actualProjectedOrbitHitMass A.val.val δ hd0 hd (physicalOrbitSeq n g hg A)

#print axioms actualCloudProjection_orbit
#print axioms actualGlobalProjectedRowMask
end
end ASEPTwoPin
