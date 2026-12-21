import SteklovAffineLipschitz
import SteklovEuclideanWeakEnergy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The actual transported, cut-glued rectangular probes are admissible
weak H¹ tests on the body. This requires no proof that the derivative
exists pointwise on the artificial vertical walls: the exact zero wall
values give a Lipschitz gluing, and the genuine Euclidean distributional
derivatives are square integrable. Rank is read back from the already
verified actual cut-and-shear injection.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ENNReal

namespace SharpSteklov

private theorem steklov_smooth_flatLipschitz_on_box {l r R : ℝ} {u : PlanarTest}
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun p : ℝ × ℝ => u p.1 p.2)
      (Icc l r ×ˢ Icc (-R) R) := by
  let D := Icc l r ×ˢ Icc (-R) R
  let F (p : ℝ × ℝ) := u p.1 p.2
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hCv : Convex ℝ D := (convex_Icc _ _).prod (convex_Icc _ _)
  have hDer : Continuous (fderiv ℝ F) := hu.continuous_fderiv le_rfl
  obtain ⟨M,hM⟩ := (hD.image hDer).isBounded.exists_norm_le
  let L : ℝ≥0 := ⟨max M 0,le_max_right M 0⟩
  refine ⟨L,?_⟩
  change LipschitzOnWith L F D
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (𝕜 := ℝ) (f := F) (s := D) (C := L) ?_ ?_ hCv
  · intro x _
    exact hu.differentiable (by norm_num) x
  · intro x hx
    change ‖fderiv ℝ F x‖ ≤ max M 0
    exact (hM _ (mem_image_of_mem _ hx)).trans (le_max_left M 0)

theorem actual_physicalCellPush_weakH1
    {C : Set Plane} (hC : IsCompact C) {D : Set Plane} (hD : IsOpen D) (hDC : D ⊆ C)
    {l r : ℝ} {a c : ℝ → ℝ} {Ka Kc ε B Z : ℝ≥0}
    (hlr : l ≤ r) (hε : 0 < (ε : ℝ))
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (haLower : ∀ x ∈ Icc l r, (ε : ℝ) ≤ a x)
    (hcBound : ∀ x ∈ Icc l r, |c x| ≤ (B : ℝ))
    (hZ : ∀ z ∈ C, |euclideanY z| ≤ (Z : ℝ))
    (u : PlanarTest) (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hEnd : ∀ y : ℝ, u l y = 0 ∧ u r y = 0) :
    ∃ L : ℝ≥0, LipschitzOnWith L (euclideanTrial (physicalCellPush l r a c u)) C ∧
      EuclideanWeakH1 D (euclideanTrial (physicalCellPush l r a c u)) := by
  let V : Set ℝ := Icc (-((Z : ℝ))) (Z : ℝ)
  obtain ⟨Ku,hKu⟩ := steklov_smooth_flatLipschitz_on_box
    (l := l) (r := r) (R := (((Z+B)/ε : ℝ≥0) : ℝ)) hu
  obtain ⟨L,hL⟩ := lipschitzOn_physicalCellPush (V := V) (Z := Z)
    hlr hε u ha hc haLower hcBound (fun z hz => abs_le.mpr hz) hKu hEnd
  have hMap : MapsTo euclideanCoordinates C (Set.univ ×ˢ V) := by
    intro z hz
    exact ⟨mem_univ _,by simpa only [euclideanCoordinates_snd] using abs_le.mp (hZ z hz)⟩
  have hComp := hL.comp euclideanCoordinates_lipschitz.lipschitzOnWith hMap
  have hLip : LipschitzOnWith L (euclideanTrial (physicalCellPush l r a c u)) C := by
    simpa only [mul_one,Function.comp_apply,euclideanCoordinates_fst,euclideanCoordinates_snd,
      euclideanTrial] using hComp
  exact ⟨L,hLip,actual_euclidean_weakH1_of_compact_Lipschitz hC hD hDC hLip⟩

def physicalEuclideanTrialLinear (l r : ℝ) (a c : ℝ → ℝ) :
    PlanarTest →ₗ[ℝ] (Plane → ℝ) where
  toFun u := euclideanTrial (physicalCellPush l r a c u)
  map_add' u v := by
    funext z
    simp [euclideanTrial]
  map_smul' q u := by
    funext z
    simp [euclideanTrial]

theorem actual_physical_cell_trial_space_weakH1
    {C : Set Plane} (hC : IsCompact C) {D : Set Plane} (hD : IsOpen D) (hDC : D ⊆ C)
    {l r h : ℝ} {a c : ℝ → ℝ} {Ka Kc ε B Z : ℝ≥0}
    (hlr : l ≤ r) (hε : 0 < (ε : ℝ))
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (haLower : ∀ x ∈ Icc l r, (ε : ℝ) ≤ a x)
    (hcBound : ∀ x ∈ Icc l r, |c x| ≤ (B : ℝ))
    (hZ : ∀ z ∈ C, |euclideanY z| ≤ (Z : ℝ))
    (W : Submodule ℝ PlanarTest) [FiniteDimensional ℝ W]
    (hSmooth : ∀ u ∈ W, ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2) ∧
      ∀ y : ℝ, u l y = 0 ∧ u r y = 0)
    (hTrace : detectsTwoTraces l r h W) :
    let S := LinearMap.range ((physicalEuclideanTrialLinear l r a c).comp W.subtype)
    Module.finrank ℝ S = Module.finrank ℝ W ∧
      ∀ v ∈ S, EuclideanWeakH1 D v ∧ ∃ L : ℝ≥0, LipschitzOnWith L v C := by
  let F := (physicalEuclideanTrialLinear l r a c).comp W.subtype
  have hScale : ∀ x ∈ Icc l r, a x ≠ 0 := fun x hx => (hε.trans_le (haLower x hx)).ne'
  have hPush := physicalCellPush_onTrial_injective a c W hScale hTrace
  have hInjective : Function.Injective F := by
    intro u v e
    apply hPush
    funext x y
    have h := congrFun e (euclideanGraph (fun _ => y) x)
    change physicalCellPush l r a c (u : PlanarTest)
        (euclideanX (euclideanGraph (fun _ => y) x)) (euclideanY (euclideanGraph (fun _ => y) x)) =
      physicalCellPush l r a c (v : PlanarTest)
        (euclideanX (euclideanGraph (fun _ => y) x)) (euclideanY (euclideanGraph (fun _ => y) x)) at h
    simpa only [euclideanX_euclideanGraph,euclideanY_euclideanGraph] using h
  refine ⟨LinearMap.finrank_range_of_inj hInjective,?_⟩
  rintro v ⟨u,rfl⟩
  obtain ⟨hDiff,hEnd⟩ := hSmooth u u.property
  obtain ⟨L,hLip,hWeak⟩ := actual_physicalCellPush_weakH1 hC hD hDC hlr hε ha hc haLower hcBound hZ
    u hDiff hEnd
  exact ⟨hWeak,⟨L,hLip⟩⟩

#print axioms actual_physicalCellPush_weakH1
#print axioms actual_physical_cell_trial_space_weakH1

end SharpSteklov
