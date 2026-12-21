import SteklovStripModes
import SteklovGraphBoundary
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
Lipschitz gluing across a vertical cut and genuine Euclidean trace
transport. Sup-product distance is used only for the Lipschitz regularity
lemma; boundary arclength is always the Euclidean Hausdorff measure.
-/
noncomputable section
open Set MeasureTheory
open scoped Interval ENNReal NNReal

namespace SharpSteklov

def cutExtend (l r : ℝ) (u : PlanarTest) (z : ℝ × ℝ) : ℝ :=
  if z.1 ∈ Icc l r then u z.1 z.2 else 0

theorem cutExtend_inside {l r : ℝ} (u : PlanarTest) {z : ℝ × ℝ} (hz : z.1 ∈ Icc l r) :
    cutExtend l r u z = u z.1 z.2 := by simp [cutExtend,hz]

theorem cutExtend_outside {l r : ℝ} (u : PlanarTest) {z : ℝ × ℝ} (hz : z.1 ∉ Icc l r) :
    cutExtend l r u z = 0 := by simp [cutExtend,hz]

/-- Piecewise extension by zero is Lipschitz without inflating the existing
constant if both exposed vertical side traces vanish identically. -/
theorem lipschitzOn_cutExtend {l r : ℝ} (hlr : l ≤ r) (K : ℝ≥0) (V : Set ℝ) (u : PlanarTest)
    (hLip : LipschitzOnWith K (fun z : ℝ × ℝ => u z.1 z.2) (Icc l r ×ˢ V))
    (hEdges : ∀ y ∈ V, u l y = 0 ∧ u r y = 0) :
    LipschitzOnWith K (cutExtend l r u) (Set.univ ×ˢ V) := by
  have cross (z z' : ℝ × ℝ) (hz : z.1 ∈ Icc l r) (hy : z.2 ∈ V) (hz' : z'.1 ∉ Icc l r) :
      dist (cutExtend l r u z) (cutExtend l r u z') ≤ (K : ℝ)*dist z z' := by
    by_cases hleft : z'.1 < l
    · let p : ℝ × ℝ := (l,z.2)
      have hp : p ∈ Icc l r ×ˢ V := ⟨left_mem_Icc.mpr hlr,hy⟩
      have hd : dist z p ≤ dist z z' := by
        change max (dist z.1 l) (dist z.2 z.2) ≤ max (dist z.1 z'.1) (dist z.2 z'.2)
        rw [dist_self,max_eq_left dist_nonneg]
        apply le_trans _ (le_max_left _ _)
        rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1),
          abs_of_nonneg (sub_nonneg.mpr (hleft.le.trans hz.1))]
        linarith
      calc
        _ = dist (u z.1 z.2) (u p.1 p.2) := by
          simp only [cutExtend_inside u hz,cutExtend_outside u hz']
          rw [show u p.1 p.2 = u l z.2 from rfl,(hEdges z.2 hy).1]
        _ ≤ (K : ℝ)*dist z p := hLip.dist_le_mul z ⟨hz,hy⟩ p hp
        _ ≤ _ := mul_le_mul_of_nonneg_left hd K.2
    · have hr : r < z'.1 := by
        by_contra he
        exact hz' ⟨le_of_not_gt hleft,le_of_not_gt he⟩
      let p : ℝ × ℝ := (r,z.2)
      have hp : p ∈ Icc l r ×ˢ V := ⟨right_mem_Icc.mpr hlr,hy⟩
      have hd : dist z p ≤ dist z z' := by
        change max (dist z.1 r) (dist z.2 z.2) ≤ max (dist z.1 z'.1) (dist z.2 z'.2)
        rw [dist_self,max_eq_left dist_nonneg]
        apply le_trans _ (le_max_left _ _)
        rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hz.2),
          abs_of_nonpos (sub_nonpos.mpr (hz.2.trans hr.le))]
        linarith
      calc
        _ = dist (u z.1 z.2) (u p.1 p.2) := by
          simp only [cutExtend_inside u hz,cutExtend_outside u hz']
          rw [show u p.1 p.2 = u r z.2 from rfl,(hEdges z.2 hy).2]
        _ ≤ (K : ℝ)*dist z p := hLip.dist_le_mul z ⟨hz,hy⟩ p hp
        _ ≤ _ := mul_le_mul_of_nonneg_left hd K.2
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  by_cases hz' : z.1 ∈ Icc l r
  · by_cases hw' : w.1 ∈ Icc l r
    · simpa only [cutExtend_inside u hz', cutExtend_inside u hw'] using
        hLip.dist_le_mul z ⟨hz',hz.2⟩ w ⟨hw',hw.2⟩
    · exact cross z w hz' hz.2 hw'
  · by_cases hw' : w.1 ∈ Icc l r
    · simpa only [dist_comm] using cross w z hw' hw.2 hz'
    · rw [cutExtend_outside u hz',cutExtend_outside u hw',dist_self]
      exact mul_nonneg K.2 dist_nonneg

def affineVerticalTest (a c : ℝ → ℝ) (u : PlanarTest) : PlanarTest :=
  fun x z => u x ((z-c x)/a x)

theorem affineVerticalTest_on_side (a c : ℝ → ℝ) (u : PlanarTest) (x y : ℝ) (ha : a x ≠ 0) :
    affineVerticalTest a c u x (c x+a x*y) = u x y := by
  unfold affineVerticalTest
  have e : (c x+a x*y-c x)/a x = y := by field_simp [ha] <;> ring
  rw [e]

theorem affineVerticalTest_end_helper {l r : ℝ} (a c : ℝ → ℝ) (u : PlanarTest)
    (h : ∀ y : ℝ, u l y = 0 ∧ u r y = 0) (z : ℝ) :
    affineVerticalTest a c u l z = 0 ∧ affineVerticalTest a c u r z = 0 :=
  ⟨(h ((z-c l)/a l)).1,(h ((z-c r)/a r)).2⟩

/-- The actual glued test retains at least the corresponding flat-side mass
on the true Euclidean graph (any signed reference height y). -/
theorem steklov_glued_side_trace {l r : ℝ} (a c : ℝ → ℝ) (u : PlanarTest) (y : ℝ)
    (ha : ∀ x ∈ Icc l r, a x ≠ 0)
    (hf : ContinuousOn (fun x => c x+a x*y) (Icc l r))
    (hu : Measurable (fun x => ENNReal.ofReal ((u x y)^2))) :
    (∫⁻ x in Icc l r, ENNReal.ofReal ((u x y)^2)) ≤
      ∫⁻ z in euclideanGraph (fun x => c x+a x*y) '' Icc l r,
        ENNReal.ofReal ((cutExtend l r (affineVerticalTest a c u) (euclideanX z,euclideanY z))^2)
          ∂Measure.hausdorffMeasure 1 := by
  let f (x : ℝ) := c x+a x*y
  have hm := euclideanGraph_measurableSet_Icc hf
  calc
    _ ≤ ∫⁻ z in euclideanGraph f '' Icc l r, ENNReal.ofReal ((u (euclideanX z) y)^2)
          ∂Measure.hausdorffMeasure 1 := steklov_actual_euclidean_graph_trace (Icc l r) f _ hu
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      rcases hz with ⟨x,hx,rfl⟩
      simp only [euclideanX_euclideanGraph,euclideanY_euclideanGraph]
      rw [cutExtend_inside (affineVerticalTest a c u) (z := (x,f x)) hx]
      rw [affineVerticalTest_on_side a c u x y (ha x hx)]

/-- Exact vertical affine change of variables, for the actual 1D inner
integral in Fubini. Independent of any differentiability in x. -/
theorem affine_vertical_interval_integral (A C h : ℝ) (hA : A ≠ 0) (f : ℝ → ℝ) :
    (∫ z in A*(-h)+C..A*h+C, f ((z-C)/A)) = A*(∫ y in -h..h, f y) := by
  have he (y : ℝ) : f ((A*y+C-C)/A) = f y := by
    congr 1
    field_simp [hA] <;> ring
  have h0 := intervalIntegral.integral_comp_mul_add
    (a := -h) (b := h) (f := fun z : ℝ => f ((z-C)/A)) hA C
  have h1 : (∫ y in -h..h, f y) = A⁻¹*(∫ z in A*(-h)+C..A*h+C, f ((z-C)/A)) := by
    simpa only [he,smul_eq_mul] using h0
  rw [h1,← mul_assoc,mul_inv_cancel₀ hA,one_mul]

#print axioms lipschitzOn_cutExtend
#print axioms steklov_glued_side_trace

end SharpSteklov
