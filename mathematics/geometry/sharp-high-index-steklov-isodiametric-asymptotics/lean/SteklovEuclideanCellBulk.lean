import SteklovEuclideanWeakEnergy
import SteklovPhysicalCellForm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
Fubini for the actual Euclidean weak-gradient energy on a real
open vertical graph cell. Boundary arclength is not pushed to the
product metric. Finite bulk energy comes from its actual L² derivatives.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval

namespace SharpSteklov

theorem euclidean_cell_bulk_fubini
    {D : Set Plane} (hD : MeasurableSet D) {l r h : ℝ} (hlr : l ≤ r)
    {a c : ℝ → ℝ} (hh : 0 ≤ h)
    (hShape : ∀ p : ℝ × ℝ, euclideanCoordinates.symm p ∈ D ↔
      p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (a p.1*(-h)+c p.1) (a p.1*h+c p.1))
    (ha : ∀ x ∈ Ioo l r, 0 ≤ a x)
    {u : PlanarTest} (hu : EuclideanWeakH1 D (euclideanTrial u)) :
    actualEuclideanWeakEnergy D (euclideanTrial u) = physicalCellBulk l r h a c u := by
  let E := euclideanCoordinates.symm ⁻¹' D
  let f (p : ℝ × ℝ) := probeEnergyDensity u p.1 p.2
  have hE : MeasurableSet E := euclideanCoordinates.symm.measurable hD
  have hI : IntegrableOn f E ((volume : Measure ℝ).prod volume) := by
    let g (z : Plane) :=
      (lineDeriv ℝ (euclideanTrial u) z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))^2 +
      (lineDeriv ℝ (euclideanTrial u) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))^2
    have hg : IntegrableOn g D := (hu.2 0).1.integrable_sq.add (hu.2 1).1.integrable_sq
    have hR := euclideanCoordinates_volumePreserving.symm.restrict_preimage_emb
      euclideanCoordinates.symm.measurableEmbedding D
    have hP : Integrable (g ∘ euclideanCoordinates.symm) (volume.restrict E) :=
      (hR.integrable_comp_emb euclideanCoordinates.symm.measurableEmbedding).2 hg
    have he : g ∘ euclideanCoordinates.symm = f := by
      funext p
      simp only [g,f,Function.comp_apply,euclideanTrial_dx,euclideanTrial_dy,probeEnergyDensity,
        ← euclideanCoordinates_fst,← euclideanCoordinates_snd,MeasurableEquiv.apply_symm_apply]
    rw [he] at hP
    exact hP
  have hi : Integrable (E.indicator f) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff hE).2 hI
  have hInner (x : ℝ) :
      (∫ y : ℝ, E.indicator f (x,y)) =
      (Ioo l r).indicator
        (fun s => ∫ z in a s*(-h)+c s..a s*h+c s, probeEnergyDensity u s z) x := by
    by_cases hx : x ∈ Ioo l r
    · let B := Ioo (a x*(-h)+c x) (a x*h+c x)
      have hEq : (fun y : ℝ => E.indicator f (x,y)) =
          B.indicator (fun y => probeEnergyDensity u x y) := by
        funext y
        have hShape' : (x,y) ∈ E ↔ y ∈ B := (hShape (x,y)).trans (and_iff_right hx)
        by_cases hy : y ∈ B
        · rw [indicator_of_mem (hShape'.2 hy),indicator_of_mem hy]
        · rw [indicator_of_notMem (fun hm => hy (hShape'.1 hm)),indicator_of_notMem hy]
      have he : a x*(-h)+c x ≤ a x*h+c x :=
        add_le_add_right (mul_le_mul_of_nonneg_left (neg_le_self hh) (ha x hx)) _
      rw [hEq,integral_indicator measurableSet_Ioo,indicator_of_mem hx,
        intervalIntegral.integral_of_le he,integral_Ioc_eq_integral_Ioo]
    · have hZero : (fun y : ℝ => E.indicator f (x,y)) = 0 := by
        funext y
        change E.indicator f (x,y) = (0 : ℝ)
        have hxy : (x,y) ∉ E := fun he => hx ((hShape (x,y)).1 he).1
        exact indicator_of_notMem hxy f
      rw [hZero,indicator_of_notMem hx]
      simp
  calc
    _ = ∫ p in E, f p ∂((volume : Measure ℝ).prod volume) := actual_euclidean_weakEnergy_cartesian D u
    _ = ∫ p, E.indicator f p ∂((volume : Measure ℝ).prod volume) := (integral_indicator hE).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, E.indicator f (x,y) := integral_prod _ hi
    _ = _ := by
      simp_rw [hInner]
      rw [integral_indicator measurableSet_Ioo,physicalCellBulk,
        intervalIntegral.integral_of_le hlr,integral_Ioc_eq_integral_Ioo]

#print axioms euclidean_cell_bulk_fubini

end SharpSteklov
