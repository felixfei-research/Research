import FermionicReservoir.LatticeReservoirState
import FermionicReservoir.EuclideanWeakAxis

/-!
# Literal one-body density of the actual lattice Slater on Euclidean configurations

The state, its cell weights, and particle coordinate measure are concrete.
The conditional interface is the literal weak derivative of every actual
normalized localized cell; no supplied marginal representatives. This
module's endpoint is Euclidean one-body density. The grid localization
product rule and final quantitative many-body kinetic bound are separate.
-/

open Filter MeasureTheory
open scoped ContDiff
namespace FermionicReservoir

private noncomputable def axisTailSplit (d n : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin (d+1))) ≃ᵐ (Fin n → AxisCell d) :=
  MeasurableEquiv.piCongrRight (fun _ => axisSplit d)

private theorem axisTailSplit_preserving (d n : ℕ) :
    MeasurePreserving (axisTailSplit d n)
      (Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))))
      (Measure.pi fun _ : Fin n => AxisCellVolume d) :=
  measurePreserving_pi _ _ (fun _ : Fin n => axisSplit_measurePreserving d)

private theorem axisSplit_cons {d n : ℕ} (z : EuclideanSpace ℝ (Fin (d+1)))
    (y : Fin n → EuclideanSpace ℝ (Fin (d+1))) :
    axisSplit d ∘ Fin.cons z y = Fin.cons (axisSplit d z) (axisTailSplit d n y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem latticeReservoir_exact_euclidean_density_of_axis_representatives {d n : ℕ}
    (δ : ℝ) (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (hC : let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
      ∀ k : ActiveReservoirIndex s a, ∃ (g : ℝ → ℝ), Continuous g ∧
        axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (latticeCell s a k) =ᵐ[volume] g) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin (d+1)) ∂volume,
      (((n+1 : ℕ) : ℝ) * (∫ y : Fin n → EuclideanSpace ℝ (Fin (d+1)),
        (latticeReservoir δ a (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin (d+1))))))) =
      a (axisSplit d z)^2 := by
  have hAxis := axisLatticeReservoir_density_of_axis_representatives (n := n) δ a haM ha hI hC
  have hMP := axisSplit_measurePreserving d
  have h := hMP.quasiMeasurePreserving.ae hAxis
  filter_upwards [h] with z hz
  have hTail :
      (∫ y : Fin n → EuclideanSpace ℝ (Fin (d+1)),
        (latticeReservoir δ a (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))))) =
      ∫ y : Fin n → AxisCell d, (axisLatticeReservoir δ a (Fin.cons (axisSplit d z) y))^2
        ∂(Measure.pi fun _ : Fin n => AxisCellVolume d) := by
    simp_rw [latticeReservoir, axisSplit_cons]
    exact (axisTailSplit_preserving d n).integral_comp' (fun y =>
      (axisLatticeReservoir δ a (Fin.cons (axisSplit d z) y))^2)
  rw [hTail]
  exact hz

private theorem euclidAxisMeasurable_transverse_equivalence {d : ℕ}
    (t : ℝ) (y : Fin d → ℝ) :
    axisSplit d ((euclidAxisMeasurable (0 : Fin (d+1))).symm (t,y)) =
      (t,(EuclideanSpace.measurableEquiv (Fin d)).symm y) := by
  change (euclidAxisMeasurable (0 : Fin (d+1))).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin d)).symm)
      ((euclidAxisMeasurable (0 : Fin (d+1))).symm (t,y)) = _
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.apply_symm_apply]
  rfl

private theorem actualCellMarginal_of_weakLocalizedCell {d : ℕ} (s : ℝ)
    (a : AxisCell d → ℝ) (haM : Measurable a)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (k : ActiveReservoirIndex s a)
    (v : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hvM : Measurable v)
    (hvI : Integrable (fun z => v z^2) volume)
    (hWeak : IsWeakEuclidCoordDerivative (0 : Fin (d+1))
      (latticeCell s a k ∘ axisSplit d) v) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (latticeCell s a k) =ᵐ[volume] g := by
  let b := latticeCell s a k
  let u := b ∘ axisSplit d
  have hMP := axisSplit_measurePreserving d
  have huM : Measurable u := (latticeCell_measurable s a haM k).comp (axisSplit d).measurable
  have huI : Integrable (fun z => u z^2) volume :=
    hMP.integrable_comp_of_integrable (latticeCell_sq_integrable s a haM hI k)
  have huN : (∫ z, u z^2) = 1 :=
    (hMP.integral_comp' (fun z => b z^2)).trans (latticeCell_normalized s a k)
  obtain ⟨g, hgC, hgA, _⟩ := euclidCoordSquareMarginal_continuous_normalized
    (0 : Fin (d+1)) u v huM hvM huI hvI huN hWeak
  refine ⟨g, hgC, ?_⟩
  filter_upwards [hgA] with t ht
  rw [← ht]
  change (∫ y : EuclideanSpace ℝ (Fin d), b (t,y)^2) =
    ∫ y : Fin d → ℝ, b (axisSplit d ((euclidAxisMeasurable (0 : Fin (d+1))).symm (t,y)))^2
  simp_rw [euclidAxisMeasurable_transverse_equivalence]
  have hY := (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm
  exact (hY.integral_comp' (fun y => b (t,y)^2)).symm

/-- The exact Euclidean density with a weak derivative premise for each actual grid
cell. This leaves precisely the cell product rule, not CDF regularity, for the
one-body part of the complete localized-reservoir proof. -/
theorem latticeReservoir_exact_euclidean_density_of_weakLocalizedCells {d n : ℕ}
    (δ : ℝ) (a : AxisCell d → ℝ) (haM : Measurable a) (ha : ∀ z, 0 ≤ a z)
    (hI : Integrable (fun z => a z^2) (AxisCellVolume d))
    (hW : let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
      ∀ k : ActiveReservoirIndex s a,
        ∃ v : EuclideanSpace ℝ (Fin (d+1)) → ℝ, Measurable v ∧
          Integrable (fun z => v z^2) volume ∧
          IsWeakEuclidCoordDerivative (0 : Fin (d+1)) (latticeCell s a k ∘ axisSplit d) v) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin (d+1)) ∂volume,
      (((n+1 : ℕ) : ℝ) * (∫ y : Fin n → EuclideanSpace ℝ (Fin (d+1)),
        (latticeReservoir δ a (Fin.cons z y))^2
        ∂(Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin (d+1))))))) =
      a (axisSplit d z)^2 := by
  apply latticeReservoir_exact_euclidean_density_of_axis_representatives δ a haM ha hI
  let s := reservoirGridSpacing (Fin (d+1)) (n+1) δ
  change ∀ k : ActiveReservoirIndex s a, ∃ g : ℝ → ℝ, Continuous g ∧
    axisMarginal (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (latticeCell s a k) =ᵐ[volume] g
  intro k
  obtain ⟨v, hvM, hvI, hvW⟩ := hW k
  exact actualCellMarginal_of_weakLocalizedCell s a haM hI k v hvM hvI hvW

end FermionicReservoir
