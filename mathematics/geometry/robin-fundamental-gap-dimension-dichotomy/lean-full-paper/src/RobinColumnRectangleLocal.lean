import RobinRectangularProductTest
import RobinPlanarFiberAE
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov FermionicReservoir
set_option maxHeartbeats 1150000
theorem convex_column_rect_exists (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    ∃ a b : ℝ, 0<a ∧ a<x ∧ x<b ∧ b<1 ∧
      ∃ η : ℝ→ℝ,ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∫ y,η y)=1 ∧
        ∀ t∈Ioo a b,∀ y∈tsupport η,planeCart t y∈K.carrier := by
  have hN:=convex_column_fiber_nonempty K (fun z hz=>((bounded_thin_limit_box D K h).1 z hz).1)
    (bounded_thin_limit_box D K h).2.1 (bounded_thin_limit_box D K h).2.2 hx
  obtain ⟨y,hy⟩:=hN
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.mp (K.open_carrier.mem_nhds (show planeCart x y∈K.carrier from hy))
  let ρ:=min (r/4) (min (x/2) ((1-x)/2))
  have hρ : 0<ρ:=lt_min (div_pos hr (by norm_num)) (lt_min (div_pos hx.1 (by norm_num)) (div_pos (sub_pos.mpr hx.2) (by norm_num)))
  have hρr : ρ≤r/4:=min_le_left _ _
  have hρx : ρ≤x/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hρx' : ρ≤(1-x)/2:=(min_le_right _ _).trans (min_le_right _ _)
  let η₀:=smoothIntervalTest (y-ρ) (y+ρ) (Nat.ceil (1/ρ))
  have hη := smoothIntervalTest_contDiff (y-ρ) (y+ρ) (Nat.ceil (1/ρ))
  have hηc:=smoothIntervalTest_hasCompactSupport (y-ρ) (y+ρ) (Nat.ceil (1/ρ))
  have hη1 : η₀ y=1 := by
    have hN : 1/ρ≤(Nat.ceil (1/ρ):ℝ)+1:=by
      linarith [Nat.le_ceil (1/ρ)]
    have H := (div_le_iff₀ hρ).mp hN
    unfold η₀ smoothIntervalTest
    rw [show y-(y-ρ)=ρ by ring,show y+ρ-y=ρ by ring,
      Real.smoothTransition.one_of_one_le H,mul_one]
  have hMass : 0<∫ t,η₀ t :=
    hη.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hηc
      (fun z=>smoothIntervalTest_nonneg _ _ _ z) (show η₀ y≠0 from by rw [hη1];norm_num)
  let η:=fun t=>(∫ z,η₀ z)⁻¹*η₀ t
  have hηS : tsupport η⊆Icc (y-ρ) (y+ρ):=by
    apply closure_minimal _ isClosed_Icc
    intro z hz
    have hZ : η₀ z≠0:=right_ne_zero_of_mul (show (∫ t,η₀ t)⁻¹*η₀ z≠0 from hz)
    exact smooth_interval_test_support _ _ _ (subset_tsupport _ hZ)
  refine ⟨x-ρ,x+ρ,by linarith,by linarith,by linarith,by linarith,η,
    contDiff_const.mul hη,hηc.mul_left,?_,?_⟩
  · unfold η
    rw [integral_const_mul,inv_mul_cancel₀ hMass.ne']
  · intro t ht z hz
    apply hBall
    rw [mem_ball]
    have hZ:=hηS hz
    have h1 : |t-x|≤ρ:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h2 : |z-y|≤ρ:=abs_le.mpr ⟨by linarith [hZ.1],by linarith [hZ.2]⟩
    apply (sq_lt_sq₀ dist_nonneg hr.le).mp
    rw [planeCart_dist_sq]
    have h1':=(pow_le_pow_left₀ (abs_nonneg _) h1 2)
    have h2':=(pow_le_pow_left₀ (abs_nonneg _) h2 2)
    rw [sq_abs] at h1' h2'
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρr),sq_pos_of_pos hr]
#print axioms convex_column_rect_exists
end RobinFull
