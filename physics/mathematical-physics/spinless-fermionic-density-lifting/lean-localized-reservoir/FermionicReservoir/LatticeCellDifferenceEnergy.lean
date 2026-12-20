import FermionicReservoir.LatticeNormalizedKinetics
import FermionicReservoir.LatticeShiftTail

/-!
# Exact cell mass cancellation in the integrated two-point envelope

The small normalized amplitudes may have very large derivatives. Multiplying
by their actual squared weights cancels the cell masses before summation.
For the phase component the remaining normalized one-body square integrates
to one, so exactly the same cancellation occurs for the CDF energy.
-/

open Set Filter MeasureTheory
open scoped BigOperators
namespace FermionicReservoir

set_option maxHeartbeats 650000

variable {d n : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

noncomputable def physicalCoordinateShift (i : Fin (d+1)) (h : ℝ) (x : Euc d) : Euc d :=
  x+EuclideanSpace.single i h

theorem physicalCoordinateShift_preserving (i : Fin (d+1)) (h : ℝ) :
    MeasurePreserving (physicalCoordinateShift i h) (volume : Measure (Euc d)) volume :=
  measurePreserving_add_right _ _

noncomputable def physicalAxisCellValue (s : ℝ) (a : AxisCell d → ℝ)
    (k : ActiveReservoirIndex s a) (x : Euc d) : ℝ :=
  latticeCell s a k (axisSplit d x)

noncomputable def actualLatticeDiffEnvelope (n : ℕ) (s : ℝ) (a : AxisCell d → ℝ)
    (i : Fin (d+1)) (q₀ : Euc d → ℝ) (h : ℝ) (k : ActiveReservoirIndex s a) (x : Euc d) : ℝ :=
  let b := physicalAxisCellValue s a k
  let m := latticeMass s a k.val
  (latticeStateWeight n s a k)^2 *
    ((actualSineBound (n+1))^2*(b (physicalCoordinateShift i h x)-b x)^2 +
      (actualSineLipschitz (n+1))^2 *
        (4*(localizedRootEnergy s a 0 q₀ k.val / m)*h^2) * (b x)^2)

theorem actualLatticeDiffEnvelope_nonneg (n : ℕ) (s : ℝ) (a : AxisCell d → ℝ)
    (i : Fin (d+1)) (q₀ : Euc d → ℝ) (h : ℝ) (k : ActiveReservoirIndex s a) (x : Euc d) :
    0 ≤ actualLatticeDiffEnvelope n s a i q₀ h k x := by
  have hE := localizedRootEnergy_nonneg s a 0 q₀ k.val
  have hm := k.property.le
  unfold actualLatticeDiffEnvelope
  positivity

theorem actualLatticeDiffEnvelope_measurable (n : ℕ) (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (i : Fin (d+1)) (q₀ : Euc d → ℝ) (h : ℝ)
    (k : ActiveReservoirIndex s a) : Measurable (actualLatticeDiffEnvelope n s a i q₀ h k) := by
  have hb : Measurable (physicalAxisCellValue s a k) :=
    (latticeCell_measurable s a ha k).comp (axisSplit d).measurable
  have hT := (physicalCoordinateShift_preserving i h).measurable
  have hD := (((hb.comp hT).sub hb).pow_const 2).const_mul ((actualSineBound (n+1))^2)
  have hP := (hb.pow_const 2).const_mul ((actualSineLipschitz (n+1))^2 *
    (4*(localizedRootEnergy s a 0 q₀ k.val / latticeMass s a k.val)*h^2))
  exact (hD.add hP).const_mul _

private theorem physicalCellDiff_sq_integrable (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (h : ℝ) (k : ActiveReservoirIndex s a) :
    Integrable (fun x => (physicalAxisCellValue s a k (physicalCoordinateShift i h x) -
      physicalAxisCellValue s a k x)^2) volume := by
  let b := physicalAxisCellValue s a k
  have hb : Measurable b := (latticeCell_measurable s a ha k).comp (axisSplit d).measurable
  have hbI : Integrable (fun x => b x^2) volume :=
    (axisSplit_measurePreserving d).integrable_comp_of_integrable (latticeCell_sq_integrable s a ha haI k)
  have hM := physicalCoordinateShift_preserving i h
  have hT := hM.integrable_comp_of_integrable hbI
  refine ((hT.add hbI).const_mul 2).mono' (((hb.comp hM.measurable).sub hb).pow_const 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    change ‖(b (physicalCoordinateShift i h x)-b x)^2‖ ≤
      2*(b (physicalCoordinateShift i h x)^2+b x^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (b (physicalCoordinateShift i h x)+b x)]

theorem actualLatticeDiffEnvelope_integrable (n : ℕ) (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q₀ : Euc d → ℝ) (h : ℝ) (k : ActiveReservoirIndex s a) :
    Integrable (actualLatticeDiffEnvelope n s a i q₀ h k) volume := by
  have hD := physicalCellDiff_sq_integrable s a ha haI i h k
  have hB : Integrable (fun x => (physicalAxisCellValue s a k x)^2) volume :=
    (axisSplit_measurePreserving d).integrable_comp_of_integrable (latticeCell_sq_integrable s a ha haI k)
  exact ((hD.const_mul _).add (hB.const_mul _)).const_mul _

theorem actualLatticeDiffEnvelope_mass_cancel {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q q₀ : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q)
    {h : ℝ} (hh : 0 < h) (k : ActiveReservoirIndex s a) :
    (∫ x, actualLatticeDiffEnvelope n s a i q₀ h k x) ≤
      h^2 / (((n+1 : ℕ) : ℝ)) *
      ((actualSineBound (n+1))^2*localizedRootEnergy s a i q k.val +
      4*(actualSineLipschitz (n+1))^2*localizedRootEnergy s a 0 q₀ k.val) := by
  let b := physicalAxisCellValue s a k
  let m := latticeMass s a k.val
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let S := actualSineBound (n+1)
  let L := actualSineLipschitz (n+1)
  let I := localizedRootEnergy s a i q k.val
  let J := localizedRootEnergy s a 0 q₀ k.val
  have hm : 0 < m := k.property
  have hN : 0 < N := by unfold N; positivity
  have hU := normalizedCell_actual_positive_shift_sq_le hs a ha haI i q hq hqI hW k hh
  change (∫ x, (b (physicalCoordinateShift i h x)-b x)^2) ≤ h^2*(I/m) at hU
  have hD := physicalCellDiff_sq_integrable s a ha haI i h k
  have hB : Integrable (fun x => (b x)^2) volume :=
    (axisSplit_measurePreserving d).integrable_comp_of_integrable (latticeCell_sq_integrable s a ha haI k)
  have hNorm : (∫ x, (b x)^2) = 1 :=
    ((axisSplit_measurePreserving d).integral_comp' (fun z => (latticeCell s a k z)^2)).trans
      (latticeCell_normalized s a k)
  change (∫ x, (latticeStateWeight n s a k)^2 *
    (S^2*(b (physicalCoordinateShift i h x)-b x)^2 +
      (L^2*(4*(J/m)*h^2))*(b x)^2)) ≤ h^2/N*(S^2*I+4*L^2*J)
  rw [integral_const_mul, integral_add (hD.const_mul _) (hB.const_mul _),
    integral_const_mul, integral_const_mul, hNorm, mul_one]
  have hw : (latticeStateWeight n s a k)^2 = m/N :=
    Real.sq_sqrt (div_nonneg hm.le hN.le)
  rw [hw]
  calc
    _ ≤ (m/N) * (S^2*(h^2*(I/m)) + L^2*(4*(J/m)*h^2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hU (sq_nonneg S)) _) (div_nonneg hm.le hN.le)
    _ = _ := by field_simp [hm.ne', hN.ne']

private theorem physical_shift_first_axis_displacement_le (i : Fin (d+1))
    (h : ℝ) (hh : 0 ≤ h) (x : Euc d) :
    |(axisSplit d (physicalCoordinateShift i h x)).1-(axisSplit d x).1| ≤ h := by
  by_cases hi : i = 0
  · subst i
    simpa [physicalCoordinateShift, axisSplit_first_translate, abs_of_nonneg hh]
  · simp [physicalCoordinateShift, axisSplit_fst, EuclideanSpace.single_apply,
      hi, Ne.symm hi, hh]

noncomputable def latticeDetNormalizationSq (n : ℕ) : ℝ :=
  ((Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹)^2

theorem latticeDetNormalizationSq_nonneg (n : ℕ) : 0 ≤ latticeDetNormalizationSq n :=
  sq_nonneg _

theorem actualCellDifference_le_physical_envelope {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q₀ : Euc d → ℝ) (hq₀ : Measurable q₀)
    (hq₀I : Integrable (fun x => q₀ x^2) volume)
    (hW₀ : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q₀)
    (h : ℝ) (hh : 0 ≤ h) (k : ActiveReservoirIndex s a) (x : Euc d) :
    (latticeStateWeight n s a k)^2 *
    actualCellDifferenceConstant (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (n := n) (latticeCell s a k) (axisSplit d x) (axisSplit d (physicalCoordinateShift i h x)) ≤
      (2*latticeDetNormalizationSq n) * actualLatticeDiffEnvelope n s a i q₀ h k x := by
  let u := latticeCell s a k
  let z := axisSplit d x
  let z' := axisSplit d (physicalCoordinateShift i h x)
  let S := actualSineBound (n+1)
  let L := actualSineLipschitz (n+1)
  let D := localizedRootEnergy s a 0 q₀ k.val / latticeMass s a k.val
  let F := cumulative (axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) u)
  let p := |F z'.1-F z.1|
  have hD : 0 ≤ D := div_nonneg (localizedRootEnergy_nonneg s a 0 q₀ k.val) k.property.le
  have hp : p ≤ (2*Real.sqrt D)*h := by
    exact (normalizedCell_actual_cdf_lipschitz hs a ha haI q₀ hq₀ hq₀I hW₀ k z.1 z'.1).trans
      (mul_le_mul_of_nonneg_left (physical_shift_first_axis_displacement_le i h hh x)
        (by positivity))
  have hp2 : p^2 ≤ 4*D*h^2 := calc
    _ ≤ ((2*Real.sqrt D)*h)^2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hD]; ring
  let A := S*|u z'-u z|
  let B := |u z| * L * p
  have hAB : (A+B)^2 ≤ 2*(S^2*(u z'-u z)^2 + L^2*(4*D*h^2)*(u z)^2) := by
    have hb : B^2 ≤ L^2*(4*D*h^2)*(u z)^2 := by
      unfold B
      simp only [mul_pow, sq_abs]
      calc
        _ ≤ ((u z)^2*L^2)*(4*D*h^2) :=
          mul_le_mul_of_nonneg_left hp2 (by positivity)
        _ = _ := by ring
    have ha : A^2 = S^2*(u z'-u z)^2 := by simp [A, mul_pow]
    nlinarith only [sq_nonneg (A-B), hb, ha]
  change (latticeStateWeight n s a k)^2 * (latticeDetNormalizationSq n*(A+B)^2) ≤
    2*latticeDetNormalizationSq n * ((latticeStateWeight n s a k)^2 *
     (S^2*(u z'-u z)^2 + L^2*(4*D*h^2)*(u z)^2))
  calc
    _ ≤ (latticeStateWeight n s a k)^2 *
          (latticeDetNormalizationSq n *
            (2*(S^2*(u z'-u z)^2+L^2*(4*D*h^2)*(u z)^2))) :=
       mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hAB (latticeDetNormalizationSq_nonneg n)) (sq_nonneg _)
    _ = _ := by ring

end FermionicReservoir
