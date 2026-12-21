import SteklovCellEnergy
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
The actual cut-and-shear map is a linear embedding of any finite trial
space distinguished by its two genuine horizontal traces.  No rank count
is presumed after deformation, and a.g. endpoint attribution is explicit.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace SharpSteklov

def physicalCellPush (l r : ℝ) (a c : ℝ → ℝ) : PlanarTest →ₗ[ℝ] PlanarTest where
  toFun u := cutExtendTest l r (affineVerticalTest a c u)
  map_add' u v := by
    funext x y
    by_cases hx : x ∈ Icc l r <;>
      simp [cutExtendTest,cutExtend,hx,affineVerticalTest,Pi.add_apply]
  map_smul' b u := by
    funext x y
    by_cases hx : x ∈ Icc l r <;>
      simp [cutExtendTest,cutExtend,hx,affineVerticalTest,Pi.smul_apply,smul_eq_mul]

theorem physicalCellPush_trace_eq {l r : ℝ} (a c : ℝ → ℝ) (u : PlanarTest)
    {x y : ℝ} (hx : x ∈ Icc l r) (ha : a x ≠ 0) :
    physicalCellPush l r a c u x (c x+a x*y) = u x y := by
  change cutExtend l r (affineVerticalTest a c u) (x,c x+a x*y) = _
  rw [cutExtend_inside (affineVerticalTest a c u) hx]
  exact affineVerticalTest_on_side a c u x y ha

theorem physicalCellPush_vanishes_outside {l r : ℝ} (a c : ℝ → ℝ) (u : PlanarTest)
    {x y : ℝ} (hx : x ∉ Icc l r) :
    physicalCellPush l r a c u x y = 0 :=
  cutExtend_outside (affineVerticalTest a c u) hx

def detectsTwoTraces (l r h : ℝ) (W : Submodule ℝ PlanarTest) : Prop :=
  ∀ u ∈ W, u ≠ 0 → ∃ x ∈ Icc l r, u x h ≠ 0 ∨ u x (-h) ≠ 0

theorem physicalCellPush_onTrial_injective {l r h : ℝ} (a c : ℝ → ℝ)
    (W : Submodule ℝ PlanarTest) (ha : ∀ x ∈ Icc l r, a x ≠ 0)
    (hTrace : detectsTwoTraces l r h W) :
    Function.Injective ((physicalCellPush l r a c).comp W.subtype) := by
  let P := (physicalCellPush l r a c).comp W.subtype
  intro f g he
  change P f = P g at he
  by_contra hne
  have hn : f-g ≠ 0 := sub_ne_zero.mpr hne
  have hnp : ((f-g : W) : PlanarTest) ≠ 0 := by
    intro e
    exact hn (Subtype.ext e)
  have hz : P (f-g) = 0 := by
    rw [map_sub,he,sub_self]
  obtain ⟨x,hx,ht⟩ := hTrace ((f-g : W) : PlanarTest) (f-g).property hnp
  have hRow (y : ℝ) : ((f-g : W) : PlanarTest) x y = 0 := by
    have hVal : physicalCellPush l r a c ((f-g : W) : PlanarTest) x (c x+a x*y) = 0 :=
      congrFun (congrFun hz x) (c x+a x*y)
    exact (physicalCellPush_trace_eq (y := y) a c ((f-g : W) : PlanarTest) hx (ha x hx)).symm.trans hVal
  have htop := hRow h
  have hbot := hRow (-h)
  exact ht.elim (fun h => h htop) (fun h => h hbot)

theorem physicalCellPush_finrank {l r h : ℝ} (a c : ℝ → ℝ)
    (W : Submodule ℝ PlanarTest) (ha : ∀ x ∈ Icc l r, a x ≠ 0)
    (hTrace : detectsTwoTraces l r h W) :
    Module.finrank ℝ (LinearMap.range ((physicalCellPush l r a c).comp W.subtype)) =
      Module.finrank ℝ W :=
  LinearMap.finrank_range_of_inj (physicalCellPush_onTrial_injective a c W ha hTrace)

#print axioms physicalCellPush_finrank

end SharpSteklov
