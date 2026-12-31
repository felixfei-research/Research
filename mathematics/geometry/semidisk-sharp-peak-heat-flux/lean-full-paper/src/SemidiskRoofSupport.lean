import SemidiskConvexGraphSlope
import Mathlib.Analysis.Convex.Deriv
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal Topology
namespace SemidiskPhysical

theorem concave_global_tangent {f:ℝ→ℝ} (hf:ConcaveOn ℝ (Icc (0:ℝ) 1) f)
    {t m:ℝ} (ht:t∈Ioo (0:ℝ) 1) (hd:HasDerivAt f m t)
    {x:ℝ} (hx:x∈Icc (0:ℝ) 1) :
    f x≤f t+m*(x-t) := by
  have hanti:=hf.slope_anti (Ioo_subset_Icc_self ht)
  rcases lt_trichotomy x t with h|rfl|h
  · have hlim:= (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsLT_le_nhdsNE t)
    have H:∀ᶠ y:ℝ in 𝓝[<] t,slope f t y≤slope f t x := by
      have hN : ∀ᶠ y:ℝ in 𝓝[<] t, x<y ∧ 0<y := (nhdsWithin_le_nhds : 𝓝[<] t≤𝓝 t)
        (Filter.inter_mem (Ioi_mem_nhds h) (Ioi_mem_nhds ht.1))
      filter_upwards [self_mem_nhdsWithin,hN] with y hy hY
      have hy':y<t:=hy
      apply hanti (show x∈Icc (0:ℝ) 1\{t} from ⟨hx,h.ne⟩)
        (show y∈Icc (0:ℝ) 1\{t} from ⟨⟨hY.2.le,hy'.le.trans ht.2.le⟩,hy'.ne⟩) hY.1.le
    have hh:=le_of_tendsto hlim H
    rw [slope_def_field] at hh
    have hneg:x-t<0:=sub_neg.mpr h
    have hP: (f x-f t)≤m*(x-t):=(le_div_iff_of_neg hneg).mp hh
    linarith
  · simp
  · have hlim:= (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsGT_le_nhdsNE t)
    have H:∀ᶠ y:ℝ in 𝓝[>] t,slope f t x≤slope f t y := by
      have hN : ∀ᶠ y:ℝ in 𝓝[>] t,y<x ∧ y<1 := (nhdsWithin_le_nhds : 𝓝[>] t≤𝓝 t)
        (Filter.inter_mem (Iio_mem_nhds h) (Iio_mem_nhds ht.2))
      filter_upwards [self_mem_nhdsWithin,hN] with y hy hY
      have hy':t<y:=hy
      apply hanti (show y∈Icc (0:ℝ) 1\{t} from ⟨⟨ht.1.le.trans hy'.le,hY.2.le⟩,hy'.ne'⟩)
        (show x∈Icc (0:ℝ) 1\{t} from ⟨hx,h.ne'⟩) hY.1.le
    have hh:=ge_of_tendsto hlim H
    rw [slope_def_field] at hh
    have hP: (f x-f t)≤m*(x-t):=(div_le_iff₀ (sub_pos.mpr h)).mp hh
    linarith

theorem roof_support_all (B:DiameterAlignedBody) {t m:ℝ} (ht:t∈Ioo (0:ℝ) 1)
    (hd:HasDerivAt B.roof m t) (z:Plane) (hz:z∈B.carrier) :
    euclideanY z≤B.roof t+m*(euclideanX z-t) := by
  have hx:=B.x_mem_unit hz
  have hy:=B.le_roof (show planeCart (euclideanX z) (euclideanY z)∈B.carrier by rwa [planeCart_reconstruct])
  exact hy.trans (concave_global_tangent B.roof_concave ht hd hx)

#print axioms concave_global_tangent
#print axioms roof_support_all
end SemidiskPhysical
