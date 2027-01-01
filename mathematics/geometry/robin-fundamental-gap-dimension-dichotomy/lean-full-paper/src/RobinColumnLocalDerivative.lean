import RobinColumnAxialEquation
import RobinColumnRectangleLocal
import RobinProfileDerivativeLift
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem column_height_continuousAt (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : ContinuousAt (columnHeight K) x := by
  let C:=boundedLimitColumn D K h
  have H : ContinuousAt C.width x:=(C.roof_continuousAt hx).sub (C.floor_continuousAt hx)
  apply H.congr
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact (bounded_limit_width D K h ht).1.symm
theorem column_profile_local_derivative (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (w : H1 K) (hF : H1Mass K w=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K w (euclideanX z))
    {a b : ℝ} (ha : 0<a) (hb : b<1)
    {η : ℝ→ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηm : ∫ y,η y=1)
    (hRect : ∀ x∈Ioo a b,∀ y∈tsupport η,planeCart x y∈K.carrier) :
    IntervalWeakDerivative (Ioo a b) (columnProfile K w) (profileRectDerivative K w η) ∧
    (∀ᵐ x ∂volume.restrict (Ioo a b),columnMomentum K w x=columnHeight K x*profileRectDerivative K w η x) := by
  let F:=columnProfile K w
  let G:=profileRectDerivative K w η
  have hFLoc : IntervalLocalIntegral (Ioo (0:ℝ) 1) F:=
    bounded_limit_profile_locally_integrable D K h ((Lp.memLp (H1Mass K w)).integrable (by norm_num)) (Lp.stronglyMeasurable _).measurable
  have hFLoc' : IntervalLocalIntegral (Ioo a b) F:=fun l r hs=>hFLoc l r (hs.trans (Ioo_subset_Ioo ha.le hb.le))
  have hW:=profile_rect_weak_derivative K w hF (column_profile_measurable K w) hFLoc' hη hηc hηm hRect
  have hG:=profile_rect_derivative_integrable K w hη hηc
  have hGm : Measurable G:=planar_slice_measurable K
    ((hη.continuous.comp euclideanY_lipschitz.continuous).measurable.mul (Lp.stronglyMeasurable (partialMap K.carrier 0 w.val)).measurable)
  have hLift:=profile_weak_derivative_lift K w hF (column_profile_measurable K w) hG hGm (C:=1) zero_le_one
    (fun z hz=>((bounded_thin_limit_box D K h).1 z hz).2) hW
  have H:=planar_fiber_local_readout K (Lp.stronglyMeasurable (partialMap K.carrier 0 w.val)).measurable hGm measurableSet_Ioo hLift
  exact ⟨hW,(ae_restrict_iff' measurableSet_Ioo).mpr H⟩
theorem column_momentum_rhs_local (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (w : H1 K) (hF : H1Mass K w=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K w (euclideanX z))
    (b E : ℝ) : IntervalLocalIntegral (Ioo (0:ℝ) 1) (fun x=>(2*b-E*columnHeight K x)*columnProfile K w x) := by
  let F:=columnProfile K w
  let H:=columnHeight K
  have hFLoc : IntervalLocalIntegral (Ioo (0:ℝ) 1) F:=
    bounded_limit_profile_locally_integrable D K h ((Lp.memLp (H1Mass K w)).integrable (by norm_num)) (Lp.stronglyMeasurable _).measurable
  have hHF : Integrable (fun x=>H x*F x) volume :=
    (planar_slice_integrable K ((Lp.memLp (H1Mass K w)).integrable (by norm_num))).congr (column_profile_mass_readout K w hF)
  intro a b' hI
  have hI₁:= (hFLoc a b' hI).const_mul (2*b)
  have hI₂:=(hHF.integrableOn (s:=Icc a b')).const_mul E
  apply (hI₁.sub hI₂).congr
  exact ae_of_all _ fun x=>by simp only [Pi.sub_apply,F,H]; ring
#print axioms column_height_continuousAt
#print axioms column_profile_local_derivative
#print axioms column_momentum_rhs_local
end RobinFull
