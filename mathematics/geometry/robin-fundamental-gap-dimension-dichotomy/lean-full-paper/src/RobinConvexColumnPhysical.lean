import RobinConvexUnitColumn
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
namespace ConvexUnitColumn
variable (K : ConvexUnitColumn)
theorem planeCart_mem_interior_of_between {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (K.floor x) (K.roof x)) : planeCart x y ∈ interior K.carrier := by
  let p := planeCart x y
  have hx' : euclideanX p = x := rfl
  have hY' : euclideanY p = y := rfl
  have hcX : ContinuousAt euclideanX p := euclideanX_lipschitz.continuous.continuousAt
  have hcY : ContinuousAt euclideanY p := euclideanY_lipschitz.continuous.continuousAt
  have hxP : euclideanX p ∈ Ioo (0 : ℝ) 1 := by simpa only [hx'] using hx
  have hF : ContinuousAt (fun z : Plane => K.floor (euclideanX z)) p :=
    (K.floor_continuousAt hxP).comp hcX
  have hG : ContinuousAt (fun z : Plane => K.roof (euclideanX z)) p :=
    (K.roof_continuousAt hxP).comp hcX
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

theorem planeCart_interior_vertical_iff {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    planeCart x y∈interior K.carrier↔y∈Ioo (K.floor x) (K.roof x) := by
  constructor
  · intro h
    have H : y∈K.verticalSection x:=show planeCart x y∈K.carrier from interior_subset h
    have h₁:=K.floor_le H
    have h₂:=K.le_roof H
    refine ⟨lt_of_le_of_ne h₁ ?_,lt_of_le_of_ne h₂ ?_⟩
    · intro he
      rw [←he] at h
      exact (K.floor_mem_actual_frontier ⟨hx.1.le,hx.2.le⟩).2 h
    · intro he
      rw [he] at h
      exact (K.roof_mem_actual_frontier ⟨hx.1.le,hx.2.le⟩).2 h
  · exact K.planeCart_mem_interior_of_between hx
end ConvexUnitColumn
def boundedLimitColumn (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0)) : ConvexUnitColumn where
  carrier:=closure K.carrier
  compact:=K.compactClosure
  convex:=K.convex.closure
  solid:=by rw [K.interiorClosure];exact K.nonempty
  left_point:=(bounded_thin_limit_box D K h).2.1
  right_point:=(bounded_thin_limit_box D K h).2.2
  x_mem_unit:=by
    intro z hz
    have hc : IsClosed {z : Point 2|euclideanX z∈Icc (0:ℝ) 1}:=
      isClosed_Icc.preimage euclideanX_lipschitz.continuous
    apply closure_minimal (s:=K.carrier) (t:={z : Point 2|euclideanX z∈Icc (0:ℝ) 1}) _ hc hz
    intro z hz
    change euclideanX z∈Icc (0:ℝ) 1
    exact Ioo_subset_Icc_self ((bounded_thin_limit_box D K h).1 z hz).1
  y_mem_unit:=by
    intro z hz
    have hc : IsClosed {z : Point 2|euclideanY z∈Icc (-1:ℝ) 1}:=
      isClosed_Icc.preimage euclideanY_lipschitz.continuous
    exact closure_minimal (fun z hz=>abs_le.mp ((bounded_thin_limit_box D K h).1 z hz).2) hc hz
theorem bounded_limit_column_fiber (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    convexOpenFiber K x=Ioo ((boundedLimitColumn D K h).floor x) ((boundedLimitColumn D K h).roof x) := by
  ext y
  change planeCart x y∈K.carrier↔_
  rw [←K.interiorClosure]
  exact (boundedLimitColumn D K h).planeCart_interior_vertical_iff hx
theorem bounded_limit_width (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    planarSliceIntegral K (fun _=>1) x=(boundedLimitColumn D K h).width x ∧
      0<(boundedLimitColumn D K h).width x := by
  let C:=boundedLimitColumn D K h
  have hF:=bounded_limit_column_fiber D K h hx
  have hN := convex_column_fiber_nonempty K (fun z hz=>((bounded_thin_limit_box D K h).1 z hz).1)
    (bounded_thin_limit_box D K h).2.1 (bounded_thin_limit_box D K h).2.2 hx
  rw [hF] at hN
  have hp : C.floor x<C.roof x:=nonempty_Ioo.mp hN
  constructor
  · rw [convex_fiber_integral,hF,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.le),smul_eq_mul,mul_one]
    rfl
  · exact sub_pos.mpr hp
#print axioms ConvexUnitColumn.planeCart_interior_vertical_iff
#print axioms bounded_limit_column_fiber
#print axioms bounded_limit_width
end RobinFull
