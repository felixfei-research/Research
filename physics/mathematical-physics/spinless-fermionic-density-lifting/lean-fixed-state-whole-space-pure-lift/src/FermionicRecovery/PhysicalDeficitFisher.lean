import FermionicRecovery.FiniteFisherDeficitRoot
import FermionicCompactness.PhysicalWeakCoordinateShifts

/-!
# The true deficit root from actual physical mask amplitudes and weak derivatives

The finite real mask list may include both real and imaginary parts of
complex lost states. Their square norms, plus a scalar slack square, form
the literal one-body deficit. We derive its actual weak Cartesian gradient
and charge each coordinate only to true physical first-particle
derivatives, retaining coefficient one. The masks themselves still come
from the separate weighted multiplier/deficit argument.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1050000

variable {d n m : ℕ}

private noncomputable def deficitLoadFirst (d n : ℕ) :
    (PhysicalPoint d × (Fin n → PhysicalPoint d)) ≃ᵐ PhysicalConfig d n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm

private theorem deficitLoadFirst_preserving (d n : ℕ) :
    MeasurePreserving (deficitLoadFirst d n)
      ((volume : Measure (PhysicalPoint d)).prod (volume : Measure (Fin n → PhysicalPoint d))) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d)
    (0 : Fin (n+1))).symm _

private theorem deficitLoadFirst_apply (z : PhysicalPoint d × (Fin n → PhysicalPoint d)) :
    deficitLoadFirst d n z = Fin.cons z.1 z.2 := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [deficitLoadFirst,MeasurableEquiv.piFinSuccAbove]

private theorem actualFirstPhysicalShift_as_product (i : Fin (d+1)) (h : ℝ)
    (x : PhysicalPoint d) (y : Fin n → PhysicalPoint d) :
    Fin.cons (x+h • EuclideanSpace.single i (1:ℝ)) y =
      Fin.cons x y+h • latticeCoordinateDirection (0 : Fin (n+1)) i := by
  funext p
  refine Fin.cases ?_ (fun j => ?_) p <;>
    simp [latticeCoordinateDirection]

noncomputable def actualPhysicalDeficitRoot
    (s : PhysicalPoint d → ℝ) (f : Fin m → PhysicalConfig d n → ℝ) (x : PhysicalPoint d) :=
  actualDeficitRoot (volume : Measure (Fin n → PhysicalPoint d)) s
    (fun j => f j ∘ deficitLoadFirst d n) x

theorem actualPhysicalDeficitRoot_sq
    (s : PhysicalPoint d → ℝ) (f : Fin m → PhysicalConfig d n → ℝ) (x : PhysicalPoint d) :
    actualPhysicalDeficitRoot s f x ^2 = s x^2 + ∑ j, ∫ y : Fin n → PhysicalPoint d, f j (Fin.cons x y)^2 := by
  unfold actualPhysicalDeficitRoot
  rw [actualDeficitRoot_sq]
  simp only [Function.comp_apply,deficitLoadFirst_apply]

theorem literal_physical_deficit_root_weak_Fisher
    (s : PhysicalPoint d → ℝ) (f : Fin m → PhysicalConfig d n → ℝ)
    (hs : Measurable s) (hs₂ : Integrable (fun x => s x^2) volume)
    (hf : ∀ j, Measurable (f j)) (hf₂ : ∀ j, Integrable (fun X => f j X^2) volume)
    (p : Fin (d+1) → PhysicalPoint d → ℝ)
    (q : Fin m → Fin (d+1) → PhysicalConfig d n → ℝ)
    (hpM : ∀ i, Measurable (p i)) (hp₂ : ∀ i, Integrable (fun x => (p i x)^2) volume)
    (hqM : ∀ j i, Measurable (q j i)) (hq₂ : ∀ j i, Integrable (fun X => (q j i X)^2) volume)
    (hp : ∀ i, IsWeakEuclidCoordDerivative i s (p i))
    (hq : ∀ j i, IsWeakDirectionalDerivative (μ := volume)
      (latticeCoordinateDirection (0 : Fin (n+1)) i) (f j) (q j i)) :
    Measurable (actualPhysicalDeficitRoot s f) ∧
    (∀ x, 0 ≤ actualPhysicalDeficitRoot s f x) ∧
    Integrable (fun x => actualPhysicalDeficitRoot s f x ^2) volume ∧
    ∃ g : Fin (d+1) → PhysicalPoint d → ℝ,
      (∀ i, Measurable (g i) ∧ Integrable (fun x => (g i x)^2) volume ∧
        IsWeakEuclidCoordDerivative i (actualPhysicalDeficitRoot s f) (g i)) ∧
      (∑ i, ∫ x, (g i x)^2) ≤ (∑ i, ∫ x, (p i x)^2)+∑ j, ∑ i, ∫ X, (q j i X)^2 := by
  let L := deficitLoadFirst d n
  let ν := (volume : Measure (Fin n → PhysicalPoint d))
  let F (j : Fin m) := f j ∘ L
  let R := actualPhysicalDeficitRoot s f
  have hL : MeasurePreserving L (volume.prod ν) volume := deficitLoadFirst_preserving d n
  have hFM (j : Fin m) : Measurable (F j) := (hf j).comp hL.measurable
  have hF₂ (j : Fin m) : Integrable (fun z => F j z^2) (volume.prod ν) :=
    hL.integrable_comp_of_integrable (hf₂ j)
  have hEach (i : Fin (d+1)) : ∃ g : PhysicalPoint d → ℝ,
      Measurable g ∧ Integrable (fun x => g x^2) volume ∧ IsWeakEuclidCoordDerivative i R g ∧
      (∫ x, g x^2) ≤ (∫ x, (p i x)^2)+∑ j, ∫ X, (q j i X)^2 := by
    let w : PhysicalPoint d := EuclideanSpace.single i (1:ℝ)
    have hBase (h : ℝ) (hh : 0 < h) :
        (∫ x, (s (x+h • w)-s x)^2) ≤ h^2 * ∫ x, (p i x)^2 := by
      have hw : h • w = EuclideanSpace.single i h := by
        apply PiLp.ext
        intro k
        by_cases he : k=i <;> simp [w,PiLp.smul_apply,EuclideanSpace.single_apply,he]
      simpa only [hw] using weakEuclidCoordinate_positive_shift_sq_le i s (p i) hs
        (hpM i) hs₂ (hp₂ i) (hp i) hh
    have hComp (j : Fin m) (h : ℝ) (hh : 0 < h) :
        (∫ z, (F j (z.1+h • w,z.2)-F j z)^2 ∂(volume.prod ν)) ≤ h^2 * ∫ X, (q j i X)^2 := by
      have hP := physical_coordinate_positive_shift_from_actual_weak (0,i) (f j) (q j i)
        (hf j) (hqM j i) (hf₂ j) (hq₂ j i) (hq j i) hh
      have hLShift (z : PhysicalPoint d × (Fin n → PhysicalPoint d)) :
          L (z.1+h • w,z.2) = L z+h • latticeCoordinateDirection (0 : Fin (n+1)) i := by
        simpa only [L,deficitLoadFirst_apply,w] using actualFirstPhysicalShift_as_product i h z.1 z.2
      have hEq := hL.integral_comp' (fun X : PhysicalConfig d n =>
        (f j (X+h • latticeCoordinateDirection (0 : Fin (n+1)) i)-f j X)^2)
      exact (by simpa only [F,Function.comp_apply,← hLShift] using hEq :
        (∫ z, (F j (z.1+h • w,z.2)-F j z)^2 ∂(volume.prod ν)) =
        ∫ X : PhysicalConfig d n, (f j (X+h • latticeCoordinateDirection (0 : Fin (n+1)) i)-f j X)^2).le.trans hP
    exact actualDeficitRoot_weak_kinetic_from_physical_component_shifts volume ν s F hs hs₂
      hFM hF₂ w (∫ x, (p i x)^2) (fun j => ∫ X, (q j i X)^2)
      (integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun a => measurePreserving_add_right volume a) hBase hComp
  choose g hgM hg₂ hgW hgK using hEach
  refine ⟨actualDeficitRoot_measurable ν s F hs hFM,(fun _ => norm_nonneg _),
    actualDeficitRoot_sq_integrable volume ν s F hs₂ hF₂,g,fun i => ⟨hgM i,hg₂ i,hgW i⟩,?_⟩
  calc
    _ ≤ ∑ i, ((∫ x, (p i x)^2)+∑ j, ∫ X, (q j i X)^2) := Finset.sum_le_sum (fun i _ => hgK i)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_comm]

end FermionicRecovery
