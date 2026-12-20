import FermionicReservoir.ReservoirDensityClosure
import FermionicReservoir.EuclideanWeakTranslation
import FermionicReservoir.RealCellKineticTail

/-!
# Actual normalized cell shift and phase constants

The kinetic quantities are for the unnormalized cutoffs of the original
amplitude. The division by the actual cell mass expresses how its
normalization enters the positive translation and the true cumulative phase.
There is no supplied derivative/marginal of the cell.
-/
open Set Filter MeasureTheory
namespace FermionicReservoir

set_option maxHeartbeats 650000

variable {d : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
private abbrev Tens (d : ℕ) := ℝ × (Fin d → ℝ)

noncomputable def localizedRootDerivative (s : ℝ) (a : AxisCell d → ℝ)
    (i : Fin (d+1)) (q : Euc d → ℝ) (k : ReservoirIndex d) (x : Euc d) : ℝ :=
  gridWeight s k x * q x + gridPartial s k x i * a (axisSplit d x)

noncomputable def localizedRootEnergy (s : ℝ) (a : AxisCell d → ℝ)
    (i : Fin (d+1)) (q : Euc d → ℝ) (k : ReservoirIndex d) : ℝ :=
  ∫ x, (localizedRootDerivative s a i q k x)^2

theorem localizedRootEnergy_nonneg (s : ℝ) (a : AxisCell d → ℝ)
    (i : Fin (d+1)) (q : Euc d → ℝ) (k : ReservoirIndex d) :
    0 ≤ localizedRootEnergy s a i q k :=
  integral_nonneg fun _ => sq_nonneg _

private theorem weakFirstAxis_div_real (u q : Tens d → ℝ)
    (h : IsFirstAxisWeakDerivative u q) (c : ℝ) :
    IsFirstAxisWeakDerivative (fun z => u z/c) (fun z => q z/c) := by
  intro φ hφ hK
  simp_rw [← mul_div_assoc]
  rw [integral_div, integral_div, h φ hφ hK, neg_div]

theorem localizedRootDerivative_measurable (s : ℝ) (a : AxisCell d → ℝ)
    (ha : Measurable a) (i : Fin (d+1)) (q : Euc d → ℝ) (hq : Measurable q)
    (k : ReservoirIndex d) : Measurable (localizedRootDerivative s a i q k) :=
  ((gridWeight_continuous s k).measurable.mul hq).add
    ((gridPartial_measurable s k i).mul (ha.comp (axisSplit d).measurable))

theorem localizedRootDerivative_sq_integrable {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q)
    (k : ReservoirIndex d) :
    Integrable (fun x => (localizedRootDerivative s a i q k x)^2) volume := by
  let E := euclidAxisMeasurable i
  let U := a ∘ axisSplit d ∘ E.symm
  let Q := q ∘ E.symm
  have hE : MeasurePreserving E volume (AxisTensorVol (Fin d)) := euclidAxisMeasurable_preserving i
  have hES := MeasurePreserving.symm E hE
  have hS := axisSplit_measurePreserving d
  have hUM : Measurable U := ha.comp (hS.measurable.comp hES.measurable)
  have hQM : Measurable Q := hq.comp hES.measurable
  have hUI : Integrable (fun z => U z^2) (AxisTensorVol (Fin d)) :=
    (hS.comp hES).integrable_comp_of_integrable haI
  have hQI : Integrable (fun z => Q z^2) (AxisTensorVol (Fin d)) :=
    hES.integrable_comp_of_integrable hqI
  have hUW : IsFirstAxisWeakDerivative U Q :=
    euclidCoordWeakDerivative_to_axis i (a ∘ axisSplit d) q hW
  obtain ⟨_, hDI, _⟩ := actualGridAxis_weak_product hs k i U Q hUM hQM hUI hQI hUW
  let D (z : Tens d) := (localizedRootDerivative s a i q k (E.symm z))^2
  have hDI' : Integrable D (AxisTensorVol (Fin d)) := hDI
  have hDC : D ∘ E = fun x => (localizedRootDerivative s a i q k x)^2 := by
    funext x
    change (localizedRootDerivative s a i q k (E.symm (E x)))^2 = _
    rw [E.symm_apply_apply]
  have hI := hE.integrable_comp_of_integrable hDI'
  exact hDC ▸ hI

private theorem normalizedCell_axis_data {s : ℝ} (hs : 0 < s) (a : AxisCell d → ℝ)
    (ha : Measurable a) (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q)
    (k : ActiveReservoirIndex s a) :
    let E := euclidAxisMeasurable i
    let B := latticeCell s a k ∘ axisSplit d ∘ E.symm
    let A (z : Tens d) := localizedRootDerivative s a i q k.val (E.symm z) /
          Real.sqrt (latticeMass s a k.val)
    Measurable B ∧ Measurable A ∧
    Integrable (fun z => B z^2) (AxisTensorVol (Fin d)) ∧
    Integrable (fun z => A z^2) (AxisTensorVol (Fin d)) ∧
    IsFirstAxisWeakDerivative B A ∧
    (∫ z, A z^2 ∂(AxisTensorVol (Fin d))) =
      localizedRootEnergy s a i q k.val / latticeMass s a k.val := by
  let E := euclidAxisMeasurable i
  have hES := MeasurePreserving.symm E (euclidAxisMeasurable_preserving i)
  have hS := axisSplit_measurePreserving d
  let U := a ∘ axisSplit d ∘ E.symm
  let Q := q ∘ E.symm
  let W := actualGridAxisWeight s k.val i
  let V := actualGridAxisDerivative s k.val i
  let G (z : Tens d) := W z*Q z+V z*U z
  let c := Real.sqrt (latticeMass s a k.val)
  have hUM : Measurable U := ha.comp (hS.measurable.comp hES.measurable)
  have hQM : Measurable Q := hq.comp hES.measurable
  have hUI : Integrable (fun z => U z^2) (AxisTensorVol (Fin d)) :=
    (hS.comp hES).integrable_comp_of_integrable haI
  have hQI : Integrable (fun z => Q z^2) (AxisTensorVol (Fin d)) :=
    hES.integrable_comp_of_integrable hqI
  have hUW : IsFirstAxisWeakDerivative U Q :=
    euclidCoordWeakDerivative_to_axis i (a ∘ axisSplit d) q hW
  obtain ⟨hGM, hGI, hGW⟩ := actualGridAxis_weak_product hs k.val i U Q hUM hQM hUI hQI hUW
  let B := latticeCell s a k ∘ axisSplit d ∘ E.symm
  let A (z : Tens d) := localizedRootDerivative s a i q k.val (E.symm z) / c
  have hB : B = fun z => W z*U z/c := by
    funext z
    simp [B, latticeCell, latticeAmplitude, W, U, c, actualGridAxisWeight, E]
  have hG : (fun z => localizedRootDerivative s a i q k.val (E.symm z)) = G := rfl
  have hA : A = fun z => G z/c := by
    funext z
    exact congrArg (fun g => g z / c) hG
  have hBI : Integrable (fun z => B z^2) (AxisTensorVol (Fin d)) :=
    (hS.comp hES).integrable_comp_of_integrable (latticeCell_sq_integrable s a ha haI k)
  have hAI : Integrable (fun z => A z^2) (AxisTensorVol (Fin d)) := by
    simp_rw [hA, div_pow]
    exact hGI.div_const _
  have hBM : Measurable B :=
    (latticeCell_measurable s a ha k).comp (hS.comp hES).measurable
  have hAM : Measurable A := by
    rw [hA]
    exact hGM.div_const _
  have hBW : IsFirstAxisWeakDerivative B A := by
    rw [hB, hA]
    exact weakFirstAxis_div_real (fun z => W z*U z) G hGW c
  have hc2 : c^2 = latticeMass s a k.val := Real.sq_sqrt k.property.le
  have hAE : (∫ z, A z^2 ∂(AxisTensorVol (Fin d))) =
      localizedRootEnergy s a i q k.val / latticeMass s a k.val := by
    change (∫ z, (localizedRootDerivative s a i q k.val (E.symm z)/c)^2
      ∂(AxisTensorVol (Fin d))) = _
    simp_rw [div_pow]
    rw [integral_div, hc2]
    exact congrArg (fun x : ℝ => x / latticeMass s a k.val)
      (hES.integral_comp' (fun x => (localizedRootDerivative s a i q k.val x)^2))
  exact ⟨hBM, hAM, hBI, hAI, hBW, hAE⟩

theorem normalizedCell_actual_positive_shift_sq_le {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (i : Fin (d+1)) (q : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i (a ∘ axisSplit d) q)
    (k : ActiveReservoirIndex s a) {h : ℝ} (hh : 0 < h) :
    (∫ x, (latticeCell s a k (axisSplit d (x+EuclideanSpace.single i h)) -
       latticeCell s a k (axisSplit d x))^2) ≤
      h^2 * (localizedRootEnergy s a i q k.val / latticeMass s a k.val) := by
  let E := euclidAxisMeasurable i
  let B := latticeCell s a k ∘ axisSplit d ∘ E.symm
  let A (z : Tens d) := localizedRootDerivative s a i q k.val (E.symm z) /
          Real.sqrt (latticeMass s a k.val)
  obtain ⟨hBM, hAM, hBI, hAI, hBW, hAE⟩ := normalizedCell_axis_data hs a ha haI i q hq hqI hW k
  have hE : MeasurePreserving E volume (AxisTensorVol (Fin d)) := euclidAxisMeasurable_preserving i
  have hP := weakFirstAxis_positive_shift_sq_le B A hBM hAM hBI hAI hBW hh
  have hBack (x : Euc d) :
      E.symm ((E x).1+h, (E x).2) = x+EuclideanSpace.single i h := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (euclidAxisMeasurable_shift_single i x h).symm
  let D (z : Tens d) := (B (z.1+h, z.2)-B z)^2
  let P (x : Euc d) := (latticeCell s a k (axisSplit d (x+EuclideanSpace.single i h)) -
       latticeCell s a k (axisSplit d x))^2
  have hDP : D ∘ E = P := by
    funext x
    change (latticeCell s a k (axisSplit d (E.symm ((E x).1+h, (E x).2))) -
      latticeCell s a k (axisSplit d (E.symm (E x))))^2 = P x
    rw [hBack, E.symm_apply_apply]
  have hInt : (∫ x, (D ∘ E) x) = ∫ z, D z ∂(AxisTensorVol (Fin d)) :=
    hE.integral_comp' D
  rw [hDP] at hInt
  exact hInt.le.trans (hP.trans_eq (congrArg (fun t : ℝ => h^2*t) hAE))

private noncomputable def firstSmallToCell (d : ℕ) : Tens d ≃ᵐ AxisCell d :=
  (MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin d)).symm

private theorem firstSmallToCell_preserving (d : ℕ) :
    MeasurePreserving (firstSmallToCell d) (AxisTensorVol (Fin d)) (AxisCellVolume d) :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm

/-- Lipschitz bound for the actual Lebesgue CDF, in terms of its own cell’s
unnormalized physical first-row energy divided by its actual mass. -/
theorem normalizedCell_actual_cdf_lipschitz {s : ℝ} (hs : 0 < s)
    (a : AxisCell d → ℝ) (ha : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (q : Euc d → ℝ) (hq : Measurable q)
    (hqI : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q)
    (k : ActiveReservoirIndex s a) (t t' : ℝ) :
    let B := latticeCell s a k
    let F := cumulative (axisMarginal
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) B)
    |F t'-F t| ≤ 2*Real.sqrt (localizedRootEnergy s a 0 q k.val /
      latticeMass s a k.val) * |t'-t| := by
  let E := euclidAxisMeasurable (0 : Fin (d+1))
  let B := latticeCell s a k ∘ axisSplit d ∘ E.symm
  let A (z : Tens d) := localizedRootDerivative s a 0 q k.val (E.symm z) /
          Real.sqrt (latticeMass s a k.val)
  obtain ⟨hBM, hAM, hBI, hAI, hBW, hAE⟩ := normalizedCell_axis_data hs a ha haI 0 q hq hqI hW k
  have hB (z : Tens d) : B z = latticeCell s a k (firstSmallToCell d z) := by
    apply congrArg (latticeCell s a k)
    change (E.trans (firstSmallToCell d)) (E.symm z) = _
    rw [MeasurableEquiv.trans_apply, E.apply_symm_apply]
  have hBN : (∫ z, B z^2 ∂(AxisTensorVol (Fin d))) = 1 := by
    simp_rw [hB]
    exact ((firstSmallToCell_preserving d).integral_comp'
      (fun z => latticeCell s a k z^2)).trans (latticeCell_normalized s a k)
  obtain ⟨g, _, hgEq, hgBound⟩ := actualAxisMarginal_continuous_normalized B A hBM hAM hBI hAI hBN hBW
  have hY := (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm
  have hMarginal (x : ℝ) :
      actualAxisMarginalTensor B x =
        axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (latticeCell s a k) x := by
    unfold actualAxisMarginalTensor axisMarginal
    simp_rw [hB]
    exact hY.integral_comp' (fun y => latticeCell s a k (x, y)^2)
  have hg : axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (latticeCell s a k) =ᵐ[volume] g := by
    filter_upwards [hgEq] with x hx
    exact (hMarginal x).symm.trans hx
  apply actualCellCDF_abs_sub_le_of_axis_bound _
    (latticeCell_sq_integrable s a ha haI k) hg
  intro x
  rw [Real.norm_of_nonneg (hgBound x).1, ← hAE]
  exact (hgBound x).2

end FermionicReservoir
