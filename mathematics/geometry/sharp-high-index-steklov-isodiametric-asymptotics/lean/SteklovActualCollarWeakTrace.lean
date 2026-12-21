import SteklovActualRotatedGraph
import SteklovEuclideanWeakEnergy
import Mathlib.Analysis.Calculus.MeanValue

/-!
A genuine rotated collar probe and its three zero cut faces. Clipping
to the reference rectangle makes the actual physical function globally
Lipschitz and hence genuine weak H¹ on any normalized convex body.
This module proves support/trace/admissibility, not the later actual
whole-body energy comparison or direct-sum count.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped Topology NNReal
namespace SharpSteklov

def collarClamp (a b x : ℝ) : ℝ := min b (max a x)

private theorem collarClamp_lipschitz (a b : ℝ) : LipschitzWith 1 (collarClamp a b) :=
  (LipschitzWith.id.const_max a).const_min b

private theorem collarClamp_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    collarClamp a b x ∈ Icc a b :=
  ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩

theorem collarClamp_eq_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) :
    collarClamp a b x=x := by simp only [collarClamp,max_eq_right hx.1,min_eq_right hx.2]

theorem collarClamp_eq_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    collarClamp a b x=a := by simp only [collarClamp,max_eq_left hx,min_eq_right hab]

theorem collarClamp_eq_right {a b x : ℝ} (hx : b ≤ x) :
    collarClamp a b x=b := min_eq_left (hx.trans (le_max_right _ _))

def collarReferencePoint (l r h : ℝ) (c : ℝ → ℝ) (z : Plane) : ℝ × ℝ :=
  let x := collarClamp l r (euclideanX z)
  (x,collarClamp (-h) h (euclideanY z-c x))

def actualClampedCollarTrial (l r h s : ℝ) (c : ℝ → ℝ) (u : PlanarTest) (z : Plane) : ℝ :=
  let p := collarReferencePoint l r h c (actualCollarFrame s z)
  u p.1 p.2

private theorem collarReferencePoint_maps_rect {l r h : ℝ} (hlr : l ≤ r) (hh : 0 ≤ h) (c : ℝ → ℝ) :
    MapsTo (collarReferencePoint l r h c) univ (Icc l r ×ˢ Icc (-h) h) := fun z _ =>
  ⟨collarClamp_mem hlr _,collarClamp_mem (neg_le_self hh) _⟩

private theorem collarReferencePoint_lipschitz {l r h : ℝ} (hlr : l ≤ r)
    {c : ℝ → ℝ} {K : ℝ≥0} (hc : LipschitzOnWith K c (Icc l r)) :
    LipschitzWith (max 1 (1+K)) (collarReferencePoint l r h c) := by
  let X (z : Plane) := collarClamp l r (euclideanX z)
  have hX : LipschitzWith 1 X := by
    simpa only [one_mul,X,Function.comp_apply] using
      (collarClamp_lipschitz l r).comp euclideanX_lipschitz
  have hcX : LipschitzWith K (fun z : Plane => c (X z)) := by
    rw [← lipschitzOnWith_univ]
    simpa only [mul_one,Function.comp_apply] using
      hc.comp hX.lipschitzOnWith (fun z _ => collarClamp_mem hlr (euclideanX z))
  have hY : LipschitzWith (1+K) (fun z : Plane => euclideanY z-c (X z)) := euclideanY_lipschitz.sub hcX
  have hY' : LipschitzWith (1+K) (fun z : Plane => collarClamp (-h) h (euclideanY z-c (X z))) := by
    simpa only [one_mul,Function.comp_apply] using (collarClamp_lipschitz (-h) h).comp hY
  exact hX.prodMk hY'

private theorem collar_smooth_test_lip {l r h : ℝ} {u : PlanarTest}
    (hu : ContDiff ℝ 1 (fun z : ℝ × ℝ => u z.1 z.2)) :
    ∃ B : ℝ≥0, LipschitzOnWith B (fun z : ℝ × ℝ => u z.1 z.2) (Icc l r ×ˢ Icc (-h) h) := by
  let S := Icc l r ×ˢ Icc (-h) h
  let F (p : ℝ × ℝ) := u p.1 p.2
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hD : Continuous (fderiv ℝ F) := hu.continuous_fderiv le_rfl
  obtain ⟨M,hM⟩ := (hc.image hD).isBounded.exists_norm_le
  refine ⟨⟨max M 0,le_max_right M 0⟩,?_⟩
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (f := F) (s := S) ?_ ?_ hcv
  · intro x _
    exact hu.differentiable (by norm_num) x
  · intro x hx
    change ‖fderiv ℝ F x‖ ≤ max M 0
    exact (hM _ (mem_image_of_mem _ hx)).trans (le_max_left M 0)

theorem actual_clamped_collar_trial_globally_lipschitz {l r h s : ℝ} (hlr : l ≤ r) (hh : 0 ≤ h)
    {c : ℝ → ℝ} {K : ℝ≥0} (hc : LipschitzOnWith K c (Icc l r))
    {u : PlanarTest} (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2)) :
    ∃ L : ℝ≥0, LipschitzWith L (actualClampedCollarTrial l r h s c u) := by
  obtain ⟨B,hB⟩ := collar_smooth_test_lip (l := l) (r := r) (h := h) hu
  let L := max 1 (1+K)
  have hP : LipschitzWith L (collarReferencePoint l r h c) := collarReferencePoint_lipschitz hlr hc
  have hRot : LipschitzWith 1 (actualCollarFrame s) := (actualCollarFrame s).isometry.lipschitz
  have hp := hP.comp hRot
  have hMap : MapsTo ((collarReferencePoint l r h c) ∘ actualCollarFrame s)
      univ (Icc l r ×ˢ Icc (-h) h) := fun x _ => collarReferencePoint_maps_rect hlr hh c (mem_univ _)
  have H := hB.comp hp.lipschitzOnWith hMap
  refine ⟨B*(L*1),?_⟩
  rw [← lipschitzOnWith_univ]
  exact H

theorem actual_clamped_collar_trial_weakH1 (B : DiameterAlignedBody) {l r h s : ℝ} (hlr : l ≤ r)
    (hh : 0 ≤ h) {c : ℝ → ℝ} {K : ℝ≥0} (hc : LipschitzOnWith K c (Icc l r))
    {u : PlanarTest} (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2)) :
    EuclideanWeakH1 (interior B.carrier) (actualClampedCollarTrial l r h s c u) ∧
      ∃ L, LipschitzOnWith L (actualClampedCollarTrial l r h s c u) B.carrier := by
  obtain ⟨L,hL⟩ := actual_clamped_collar_trial_globally_lipschitz (s := s) hlr hh hc hu
  exact ⟨actual_euclidean_weakH1_of_compact_Lipschitz B.compact isOpen_interior interior_subset
    hL.lipschitzOnWith,⟨L,hL.lipschitzOnWith⟩⟩

theorem actual_clamped_collar_trial_value {l r h s : ℝ} {c : ℝ → ℝ} {u : PlanarTest} {x y : ℝ}
    (hx : x ∈ Icc l r) (hy : y-c x ∈ Icc (-h) h) :
    actualClampedCollarTrial l r h s c u ((actualCollarFrame s).symm (planeCart x y)) =
      u x (y-c x) := by
  simp only [actualClampedCollarTrial,LinearIsometryEquiv.apply_symm_apply,collarReferencePoint,
    planeCart_x,planeCart_y,collarClamp_eq_of_mem hx,collarClamp_eq_of_mem hy]

theorem actual_clamped_collar_trial_zero_off_three_cut_faces
    {l r h s : ℝ} (hlr : l ≤ r) (hh : 0 ≤ h) {c : ℝ → ℝ} {u : PlanarTest}
    (hEnds : ∀ y, u l y=0 ∧ u r y=0) (hBot : ∀ x, u x (-h)=0) {x y : ℝ}
    (hCut : x ≤ l ∨ r ≤ x ∨ (x ∈ Icc l r ∧ y-c x ≤ -h)) :
    actualClampedCollarTrial l r h s c u ((actualCollarFrame s).symm (planeCart x y)) = 0 := by
  rcases hCut with h|h|⟨hx,hy⟩
  · simp only [actualClampedCollarTrial,LinearIsometryEquiv.apply_symm_apply,collarReferencePoint,
      planeCart_x,planeCart_y,collarClamp_eq_left hlr h]
    exact (hEnds _).1
  · simp only [actualClampedCollarTrial,LinearIsometryEquiv.apply_symm_apply,collarReferencePoint,
      planeCart_x,planeCart_y,collarClamp_eq_right h]
    exact (hEnds _).2
  · simp only [actualClampedCollarTrial,LinearIsometryEquiv.apply_symm_apply,collarReferencePoint,
      planeCart_x,planeCart_y,collarClamp_eq_of_mem hx,collarClamp_eq_left (neg_le_self hh) hy,hBot]

#print axioms actual_clamped_collar_trial_weakH1
#print axioms actual_clamped_collar_trial_zero_off_three_cut_faces
end SharpSteklov
