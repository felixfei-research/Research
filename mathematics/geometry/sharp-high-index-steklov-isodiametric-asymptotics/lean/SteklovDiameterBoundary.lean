import SteklovDiameterTrim
import Mathlib.Topology.Order.LeftRightNhds

/-!
The actual boundary over interior abscissas of a diameter-aligned convex
body consists exactly of its upper and lower vertical section graphs.
This identifies the measured graph patches with physical boundary.
-/
noncomputable section
open Set Metric Filter
open scoped Topology

namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

theorem verticalSection_convex (x : ℝ) : Convex ℝ (K.verticalSection x) := by
  intro p hp q hq a b ha hb hab
  change planeCart x (a*p+b*q) ∈ K.carrier
  have h := K.convex hp hq ha hb hab
  rw [← planeCart_affine] at h
  have e : a*x+b*x=x := by rw [← add_mul, hab, one_mul]
  rwa [e] at h

theorem verticalSection_eq_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    K.verticalSection x = Icc (K.floor x) (K.roof x) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact fun _ hy => ⟨K.floor_le hy,K.le_roof hy⟩
  · have hp := K.floor_mem hx
    have hq := K.roof_mem hx
    have e : segment ℝ (K.floor x) (K.roof x) = Icc (K.floor x) (K.roof x) :=
      segment_eq_Icc (K.floor_le hq)
    rw [← e]
    exact (K.verticalSection_convex x).segment_subset hp hq

theorem roof_continuousAt_central {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt K.roof x := by
  let ε := min (x/2) ((1-x)/2)
  have hε : 0 < ε := lt_min (div_pos hx.1 (by norm_num)) (div_pos (sub_pos.mpr hx.2) (by norm_num))
  have hεx : ε < x := (min_le_left _ _).trans_lt (by linarith [hx.1])
  have hxε : x < 1-ε := by have := min_le_right (x/2) ((1-x)/2); linarith [hx.2]
  obtain ⟨q,_,_,_,_,hF,_⟩ := K.width_trimmed_positive_and_lip ε hε
  exact hF.continuousOn.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hεx hxε) Ioo_subset_Icc_self)

theorem floor_continuousAt_central {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt K.floor x := by
  let ε := min (x/2) ((1-x)/2)
  have hε : 0 < ε := lt_min (div_pos hx.1 (by norm_num)) (div_pos (sub_pos.mpr hx.2) (by norm_num))
  have hεx : ε < x := (min_le_left _ _).trans_lt (by linarith [hx.1])
  have hxε : x < 1-ε := by have := min_le_right (x/2) ((1-x)/2); linarith [hx.2]
  obtain ⟨q,_,_,_,_,_,hG⟩ := K.width_trimmed_positive_and_lip ε hε
  have h := hG.continuousOn.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hεx hxε) Ioo_subset_Icc_self)
  simpa only [neg_neg] using h.neg

theorem planeCart_mem_interior_of_between {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (K.floor x) (K.roof x)) : planeCart x y ∈ interior K.carrier := by
  let p := planeCart x y
  have hx' : euclideanX p = x := rfl
  have hY' : euclideanY p = y := rfl
  have hcX : ContinuousAt euclideanX p := euclideanX_lipschitz.continuous.continuousAt
  have hcY : ContinuousAt euclideanY p := euclideanY_lipschitz.continuous.continuousAt
  have hxP : euclideanX p ∈ Ioo (0 : ℝ) 1 := by simpa only [hx'] using hx
  have hF : ContinuousAt (fun z : Plane => K.floor (euclideanX z)) p :=
    (K.floor_continuousAt_central hxP).comp hcX
  have hG : ContinuousAt (fun z : Plane => K.roof (euclideanX z)) p :=
    (K.roof_continuousAt_central hxP).comp hcX
  have hFirst : ∀ᶠ z in 𝓝 p, euclideanX z ∈ Ioo (0 : ℝ) 1 :=
    hcX.eventually (by rw [hx']; exact Ioo_mem_nhds hx.1 hx.2)
  have hBelow : ∀ᶠ z in 𝓝 p, K.floor (euclideanX z) < euclideanY z :=
    hF.eventually_lt hcY (by simpa only [hx',hY'] using hy.1)
  have hAbove : ∀ᶠ z in 𝓝 p, euclideanY z < K.roof (euclideanX z) :=
    hcY.eventually_lt hG (by simpa only [hx',hY'] using hy.2)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hFirst,hBelow,hAbove] with z hz h₁ h₂
  rw [← planeCart_reconstruct z]
  change euclideanY z ∈ K.verticalSection (euclideanX z)
  rw [K.verticalSection_eq_Icc ⟨hz.1.le,hz.2.le⟩]
  exact ⟨h₁.le,h₂.le⟩

private theorem dist_cart_same_x (x y y' : ℝ) :
    dist (planeCart x y) (planeCart x y') = |y-y'| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [planeCart_dist_sq,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,sq_abs]

theorem roof_mem_actual_frontier {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    planeCart x (K.roof x) ∈ frontier K.carrier := by
  rw [frontier,K.compact.isClosed.closure_eq]
  refine ⟨K.roof_mem hx,?_⟩
  intro hi
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have he : K.roof x+d/2 ∈ K.verticalSection x := by
    apply hBall
    rw [mem_ball,dist_cart_same_x,show K.roof x+d/2-K.roof x=d/2 by ring,
      abs_of_pos (div_pos hd (by norm_num))]
    linarith
  have h := K.le_roof he
  linarith

theorem floor_mem_actual_frontier {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    planeCart x (K.floor x) ∈ frontier K.carrier := by
  rw [frontier,K.compact.isClosed.closure_eq]
  refine ⟨K.floor_mem hx,?_⟩
  intro hi
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have he : K.floor x-d/2 ∈ K.verticalSection x := by
    apply hBall
    rw [mem_ball,dist_cart_same_x,show K.floor x-d/2-K.floor x= -(d/2) by ring,
      abs_neg,abs_of_pos (div_pos hd (by norm_num))]
    linarith
  have h := K.floor_le he
  linarith

theorem actual_frontier_vertical_iff {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    planeCart x y ∈ frontier K.carrier ↔ y=K.roof x ∨ y=K.floor x := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  constructor
  · intro hb
    rw [frontier,K.compact.isClosed.closure_eq] at hb
    have hy : y ∈ K.verticalSection x := hb.1
    have hl := K.floor_le hy
    have hh := K.le_roof hy
    by_contra e
    have hL : y ≠ K.floor x := fun a => e (Or.inr a)
    have hR : y ≠ K.roof x := fun a => e (Or.inl a)
    exact hb.2 (K.planeCart_mem_interior_of_between hx
      ⟨lt_of_le_of_ne hl hL.symm,lt_of_le_of_ne hh hR⟩)
  · rintro (rfl|rfl)
    · exact K.roof_mem_actual_frontier hx'
    · exact K.floor_mem_actual_frontier hx'

end DiameterAlignedBody

#print axioms DiameterAlignedBody.actual_frontier_vertical_iff

end SharpSteklov
