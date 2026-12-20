import FermionicReservoir.LatticeEuclideanDensity
import FermionicReservoir.WeakGridMultiplication

/-!
# Spatial density closure from the original root amplitude's actual weak derivative

The lattice state is the existing real Slater merge, with the exact masses
and cutoff. The only weak input here concerns the original physical
amplitude, not each constructed cell. The genuine grid line product
rule supplies all normalized cell weak derivatives and thus their
genuine CDF marginals. Exact density follows on Euclidean configuration
volume. The final state kinetic bound remains a separate theorem.
-/

open Set Filter MeasureTheory

namespace FermionicReservoir
variable {d : ℕ}

private noncomputable def smallAxisToCell (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃ᵐ AxisCell d :=
  (MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin d)).symm

private theorem smallAxisToCell_preserving (d : ℕ) :
    MeasurePreserving (smallAxisToCell d) (AxisTensorVol (Fin d)) (AxisCellVolume d) :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm

private theorem smallAxisToCell_factor {d : ℕ} (z : ℝ × (Fin d → ℝ)) :
    axisSplit d ((euclidAxisMeasurable (0 : Fin (d+1))).symm z) = smallAxisToCell d z := by
  change ((euclidAxisMeasurable (0 : Fin (d+1))).trans (smallAxisToCell d))
    ((euclidAxisMeasurable (0 : Fin (d+1))).symm z) = _
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.apply_symm_apply]

private theorem weakAxis_div_const (u a : ℝ × (Fin d → ℝ) → ℝ)
    (hu : IsFirstAxisWeakDerivative u a) (C : ℝ) :
    IsFirstAxisWeakDerivative (fun z => u z/C) (fun z => a z/C) := by
  intro φ hφ hK
  simp_rw [← mul_div_assoc]
  rw [integral_div, integral_div, hu φ hφ hK, neg_div]

private theorem latticeCell_has_genuine_axis_marginal
    {s : ℝ} (hs : 0 < s) (a : AxisCell d → ℝ) (haM : Measurable a)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (q : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hqM : Measurable q)
    (hqI : Integrable (fun z => q z^2) volume)
    (hWeak : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q)
    (k : ActiveReservoirIndex s a) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (latticeCell s a k) =ᵐ[volume] g := by
  let i : Fin (d+1) := 0
  let E := euclidAxisMeasurable i
  let P := smallAxisToCell d
  have hP := smallAxisToCell_preserving d
  have hE := MeasurePreserving.symm E (euclidAxisMeasurable_preserving i)
  let U := a ∘ P
  let Q := q ∘ E.symm
  have hQ : Integrable (fun z => Q z^2) (AxisTensorVol (Fin d)) :=
    hE.integrable_comp_of_integrable hqI
  have hU : Integrable (fun z => U z^2) (AxisTensorVol (Fin d)) :=
    hP.integrable_comp_of_integrable haI
  have hUM : Measurable U := haM.comp P.measurable
  have hQM : Measurable Q := hqM.comp E.symm.measurable
  have hW : IsFirstAxisWeakDerivative U Q := by
    have h := euclidCoordWeakDerivative_to_axis i (a ∘ axisSplit d) q hWeak
    have hEq : ((a ∘ axisSplit d) ∘ E.symm) = U := by
      funext z
      exact congrArg a (smallAxisToCell_factor z)
    rw [hEq] at h
    exact h
  let W := actualGridAxisWeight s k.val i
  let V := actualGridAxisDerivative s k.val i
  let D (z : ℝ × (Fin d → ℝ)) := W z*Q z+V z*U z
  obtain ⟨hDM, hDI, hDW⟩ := actualGridAxis_weak_product hs k.val i U Q hUM hQM hU hQ hW
  let c := Real.sqrt (latticeMass s a k.val)
  let B := latticeCell s a k ∘ P
  let A (z : ℝ × (Fin d → ℝ)) := D z/c
  have hBP (z : ℝ × (Fin d → ℝ)) : B z = (W z*U z)/c := by
    change gridWeight s k.val ((axisSplit d).symm (P z)) * a (P z) / c =
      gridWeight s k.val (E.symm z) * a (P z) / c
    have hz : (axisSplit d).symm (P z) = E.symm z := by
      rw [← smallAxisToCell_factor z]
      exact (axisSplit d).symm_apply_apply _
    rw [hz]
  have hBW : IsFirstAxisWeakDerivative B A := by
    have h := weakAxis_div_const (fun z => W z*U z) D hDW c
    have hBF : (fun z => W z*U z/c) = B := (funext hBP).symm
    rw [hBF] at h
    exact h
  have hBM : Measurable B := (latticeCell_measurable s a haM k).comp P.measurable
  have hBI : Integrable (fun z => B z^2) (AxisTensorVol (Fin d)) :=
    hP.integrable_comp_of_integrable (latticeCell_sq_integrable s a haM haI k)
  have hBN : (∫ z, B z^2 ∂(AxisTensorVol (Fin d))) = 1 :=
    (hP.integral_comp' (fun z => latticeCell s a k z^2)).trans (latticeCell_normalized s a k)
  have hAM : Measurable A := hDM.div_const _
  have hAI : Integrable (fun z => A z^2) (AxisTensorVol (Fin d)) := by
    simp_rw [A, div_pow]
    exact hDI.div_const _
  obtain ⟨g, hgC, hgEq, _⟩ := actualAxisMarginal_continuous_normalized B A hBM hAM hBI hAI hBN hBW
  refine ⟨g, hgC, ?_⟩
  have hY := (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm
  have hMarginal (t : ℝ) :
      actualAxisMarginalTensor B t =
        axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (latticeCell s a k) t :=
    hY.integral_comp' (fun y => latticeCell s a k (t,y)^2)
  filter_upwards [hgEq] with t ht
  exact (hMarginal t).symm.trans ht

theorem latticeReservoir_exact_euclidean_density_of_input_weakDerivative {d n : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (haI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (q : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hqM : Measurable q)
    (hqI : Integrable (fun z => q z^2) volume)
    (hWeak : IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (a ∘ axisSplit d) q) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin (d+1)) ∂volume,
      (((n+1 : ℕ) : ℝ) * (∫ y : Fin n → EuclideanSpace ℝ (Fin (d+1)),
        (latticeReservoir δ a (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin (d+1))))))) =
      a (axisSplit d z)^2 := by
  apply latticeReservoir_exact_euclidean_density_of_axis_representatives δ a haM ha haI
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  have hs : 0 < s := div_pos hδ (by positivity)
  change ∀ k : ActiveReservoirIndex s a, ∃ g : ℝ → ℝ, Continuous g ∧
    axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (latticeCell s a k) =ᵐ[volume] g
  intro k
  exact latticeCell_has_genuine_axis_marginal hs a haM haI q hqM hqI hWeak k

end FermionicReservoir
