import RobinThinFiberGeometryLimit
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1050000
theorem bounded_thin_closure_ends (K : DiameterAlignedBody) :
    planeCart 0 0∈closure (boundedThinRegion K).carrier ∧ planeCart 1 0∈closure (boundedThinRegion K).carrier := by
  let t:=anisotropicHomeo 0 1 (alignedThickness K) zero_lt_one (aligned_thickness_spec K).2.1
  have hE : closure (boundedThinRegion K).carrier=t ⁻¹' K.carrier := by
    change closure (t ⁻¹' (alignedRobinRegion K).carrier)=_
    rw [←t.preimage_closure,aligned_robin_closure]
  rw [hE]
  constructor
  · change anisotropicPull 0 1 (alignedThickness K) (planeCart 0 0)∈K.carrier
    simpa [anisotropicPull,planeCart_x,planeCart_y] using K.left_point
  · change anisotropicPull 0 1 (alignedThickness K) (planeCart 1 0)∈K.carrier
    simpa [anisotropicPull,planeCart_x,planeCart_y] using K.right_point
theorem bounded_thin_limit_box (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0)) :
    (∀ z∈K.carrier, euclideanX z∈Ioo (0:ℝ) 1 ∧ |euclideanY z|≤1) ∧
      planeCart 0 0∈closure K.carrier ∧ planeCart 1 0∈closure K.carrier := by
  let J:=fun n=>boundedThinRegion (D n)
  have hBox (z : Point 2) (hz : z∈K.carrier) : euclideanX z∈Ioo (0:ℝ) 1 ∧ |euclideanY z|≤1 := by
    obtain ⟨n,hn⟩:=(region_hausdorff_compact_inside J K h {z} isCompact_singleton (singleton_subset_iff.mpr hz)).exists
    exact bounded_thin_region_box (D n) (hn (mem_singleton z))
  have H:=hausdorff_common_subset (fun n=>closure (J n).carrier) (closure K.carrier)
    (fun n=>(J n).compactClosure) (fun n=>(J n).nonempty.closure) K.compactClosure K.nonempty.closure h
    (B:={planeCart 0 0,planeCart 1 0}) (fun n z hz=>by
      rcases hz with rfl|rfl
      · exact (bounded_thin_closure_ends (D n)).1
      · exact (bounded_thin_closure_ends (D n)).2)
  exact ⟨hBox,H (by simp),H (by simp)⟩
theorem convex_column_fiber_nonempty (K : Region 2)
    (hX : ∀ z∈K.carrier,euclideanX z∈Ioo (0:ℝ) 1)
    (hL : planeCart 0 0∈closure K.carrier) (hR : planeCart 1 0∈closure K.carrier)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : (convexOpenFiber K x).Nonempty := by
  obtain ⟨p,hp⟩:=K.nonempty
  have hpX:=hX p hp
  by_cases h : x≤euclideanX p
  · let s:=1-x/euclideanX p
    have hs : 0≤s:=sub_nonneg.mpr ((div_le_iff₀ hpX.1).mpr (by simpa using h))
    have hs1 : s<1:=by dsimp [s]; have H:=div_pos hx.1 hpX.1;linarith
    have H:=dilation_inward K hp hs hs1 ⟨planeCart 0 0,hL,rfl⟩
    let z:=dilation p s (planeCart 0 0)
    have he : euclideanX z=x := by
      change p 0+s*((planeCart 0 0) 0-p 0)=x
      change euclideanX p+s*(0-euclideanX p)=x
      dsimp [s];field_simp [hpX.1.ne'];ring
    exact ⟨euclideanY z,by change planeCart x (euclideanY z)∈K.carrier; rw [←he,planeCart_reconstruct];exact H⟩
  · let s:=(x-euclideanX p)/(1-euclideanX p)
    have hs : 0≤s:=div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hpX.2.le)
    have hs1 : s<1:=(div_lt_iff₀ (sub_pos.mpr hpX.2)).mpr (by linarith [hx.2])
    have H:=dilation_inward K hp hs hs1 ⟨planeCart 1 0,hR,rfl⟩
    let z:=dilation p s (planeCart 1 0)
    have he : euclideanX z=x := by
      change p 0+s*((planeCart 1 0) 0-p 0)=x
      change euclideanX p+s*(1-euclideanX p)=x
      dsimp [s];field_simp [sub_ne_zero.mpr hpX.2.ne'];ring
    exact ⟨euclideanY z,by change planeCart x (euclideanY z)∈K.carrier; rw [←he,planeCart_reconstruct];exact H⟩
#print axioms bounded_thin_closure_ends
#print axioms bounded_thin_limit_box
#print axioms convex_column_fiber_nonempty
end RobinFull
