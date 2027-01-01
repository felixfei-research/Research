import RobinBoundedThinLimitEquation
import RobinPlanarFiberAE
import RobinLocalScalarPrimitive
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1450000
def columnHeight (K : Region 2) (x : ℝ) := planarSliceIntegral K (fun _=>1) x
def columnProfile (K : Region 2) (w : H1 K) := convexFiberMean K (H1Mass K w)
def columnMomentum (K : Region 2) (w : H1 K) := planarSliceIntegral K (partialMap K.carrier 0 w.val)
theorem column_momentum_integrable (K : Region 2) (w : H1 K) : Integrable (columnMomentum K w) volume :=
  planar_slice_integrable K ((Lp.memLp (partialMap K.carrier 0 w.val)).integrable (by norm_num))
theorem column_momentum_measurable (K : Region 2) (w : H1 K) : Measurable (columnMomentum K w) :=
  planar_slice_measurable K (Lp.stronglyMeasurable _).measurable
theorem column_profile_measurable (K : Region 2) (w : H1 K) : Measurable (columnProfile K w) :=
  convex_fiber_mean_measurable K (Lp.stronglyMeasurable _).measurable
theorem column_profile_mass_readout (K : Region 2) (w : H1 K)
    (hF : H1Mass K w=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K w (euclideanX z)) :
    ∀ᵐ x ∂(volume:Measure ℝ),planarSliceIntegral K (H1Mass K w) x=columnHeight K x*columnProfile K w x :=
  planar_fiber_mean_readout K (Lp.stronglyMeasurable _).measurable (column_profile_measurable K w) hF
theorem column_axial_weak_momentum (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (w : H1 K) (hF : H1Mass K w=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K w (euclideanX z))
    (b E : ℝ)
    (hEq : ∀ g : ℝ→ℝ,ContDiff ℝ ∞ g→HasCompactSupport g→∀ a : ℝ,0<a→(∀ x∉Ioo a (1-a),g x=0)→
      (∫ z,deriv g (euclideanX z)*partialMap K.carrier 0 w.val z ∂BulkMeasure K.carrier)+
        b*(∫ z,boundedLimitCoeff K g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier)=
        E*(∫ z,g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier)) :
    IntervalWeakDerivative (Ioo (0:ℝ) 1) (columnMomentum K w) (fun x=>(2*b-E*columnHeight K x)*columnProfile K w x) := by
  intro g hg hgc hS
  let F:=columnProfile K w
  let H:=columnHeight K
  let P:=columnMomentum K w
  have hFi : IntervalLocalIntegral (Ioo (0:ℝ) 1) F:=
    bounded_limit_profile_locally_integrable D K h ((Lp.memLp (H1Mass K w)).integrable (by norm_num)) (Lp.stronglyMeasurable _).measurable
  obtain ⟨a,ha,hTrim⟩ : ∃ a>0,tsupport g⊆Ioo a (1-a) := by
    by_cases hn : (tsupport g).Nonempty
    · obtain ⟨x,hx,hmin⟩:=hgc.isCompact.exists_isMinOn hn continuous_id.continuousOn
      obtain ⟨y,hy,hmax⟩:=hgc.isCompact.exists_isMaxOn hn continuous_id.continuousOn
      let a:=min x (1-y)/2
      have hp : 0<a:=div_pos (lt_min (hS hx).1 (sub_pos.mpr (hS hy).2)) (by norm_num)
      refine ⟨a,hp,fun z hz=>⟨?_,?_⟩⟩
      · have L : x≤z:=hmin hz
        dsimp [a];linarith [min_le_left x (1-y),(hS hx).1]
      · have L : z≤y:=hmax hz
        dsimp [a];linarith [min_le_right x (1-y),(hS hy).2]
    · exact ⟨1,zero_lt_one,by rw [Set.not_nonempty_iff_eq_empty.mp hn];exact empty_subset _⟩
  have hs : ∀ x∉Ioo a (1-a),g x=0:=fun x hx=>Function.notMem_support.mp (fun hz=>hx (hTrim (subset_tsupport _ hz)))
  have EQ:=hEq g hg hgc a ha hs
  obtain ⟨C,hC,hCb⟩:=continuous_compact_abs_bound hg.continuous hgc
  obtain ⟨C',hC',hCb'⟩:=continuous_compact_abs_bound (hg.continuous_deriv (by simp)) hgc.deriv
  have h0 := planar_slice_test K ((Lp.memLp (partialMap K.carrier 0 w.val)).integrable (by norm_num)) (deriv g)
    (hg.continuous_deriv (by simp)).measurable C' hCb'
  change (∫ z,deriv g (euclideanX z)*partialMap K.carrier 0 w.val z ∂BulkMeasure K.carrier)=∫ x,deriv g x*P x at h0
  have h1 := planar_slice_test K ((Lp.memLp (H1Mass K w)).integrable (by norm_num)) g hg.continuous.measurable C hCb
  change (∫ z,g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier)=∫ x,g x*planarSliceIntegral K (H1Mass K w) x at h1
  have h1' : (∫ z,g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier)=∫ x,g x*(H x*F x) := by
    rw [h1]
    apply integral_congr_ae
    filter_upwards [column_profile_mass_readout K w hF] with x hx
    rw [hx]
  obtain ⟨δ,hδ,hδB⟩:=bounded_limit_fiber_width_uniform D K h
    (show Icc a (1-a)⊆Ioo (0:ℝ) 1 from fun x hx=>⟨ha.trans_le hx.1,by linarith [hx.2]⟩)
  have hCoff : ∀ x,|boundedLimitCoeff K g x|≤2*C/δ := by
    intro x
    by_cases hx : x∈Icc a (1-a)
    · have hWidth : δ≤H x:=hδB x hx
      unfold boundedLimitCoeff
      change |2*g x/H x|≤_
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (hδ.trans_le hWidth)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hCb x) (by norm_num)) (hδ.trans_le hWidth).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hC) hδ hWidth)
    · have hz:=hs x (fun H=>hx (Ioo_subset_Icc_self H))
      simp [boundedLimitCoeff,hz,show 0≤2*C/δ by positivity]
  have h2 := planar_slice_test K ((Lp.memLp (H1Mass K w)).integrable (by norm_num)) (boundedLimitCoeff K g)
    (bounded_limit_coeff_measurable K hg.continuous.measurable) (2*C/δ) hCoff
  change (∫ z,boundedLimitCoeff K g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier)=
    ∫ x,boundedLimitCoeff K g x*planarSliceIntegral K (H1Mass K w) x at h2
  have h2' : (∫ z,boundedLimitCoeff K g (euclideanX z)*H1Mass K w z ∂BulkMeasure K.carrier)=
      ∫ x,2*(g x*F x) := by
    rw [h2]
    apply integral_congr_ae
    filter_upwards [column_profile_mass_readout K w hF] with x hx
    rw [hx]
    change 2*g x/H x*(H x*F x)=_
    by_cases hX:x∈Ioo a (1-a)
    · have hI : x∈Ioo (0:ℝ) 1:=⟨ha.trans hX.1,by linarith [hX.2]⟩
      have hP : 0<H x := by
        rw [show H x=planarSliceIntegral K (fun _=>1) x from rfl,(bounded_limit_width D K h hI).1]
        exact (bounded_limit_width D K h hI).2
      field_simp [hP.ne']
    · rw [hs x hX,mul_zero,zero_div,zero_mul,zero_mul,mul_zero]
  rw [h0,h1',h2',integral_const_mul] at EQ
  have hIF:=local_integral_mul_cutoff hFi hg.continuous (hTrim.trans Ioo_subset_Icc_self)
    (show Icc a (1-a)⊆Ioo (0:ℝ) 1 from fun x hx=>⟨ha.trans_le hx.1,by linarith [hx.2]⟩)
  have hIH : Integrable (fun x=>g x*(H x*F x)) volume:=by
    have H':= (planar_slice_integrable K ((Lp.memLp (H1Mass K w)).integrable (by norm_num))).bdd_mul'
      hg.continuous.aestronglyMeasurable (ae_of_all _ hCb)
    apply H'.congr
    filter_upwards [column_profile_mass_readout K w hF] with x hx
    rw [hx]
  have he : (∫ x,g x*((2*b-E*H x)*F x))=2*b*(∫ x,g x*F x)-E*(∫ x,g x*(H x*F x)) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_sub (hIF.const_mul _) (hIH.const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by ring
  change (∫ x,deriv g x*P x)=-(∫ x,g x*((2*b-E*H x)*F x))
  rw [he]
  linarith
#print axioms column_momentum_integrable
#print axioms column_momentum_measurable
#print axioms column_profile_measurable
#print axioms column_profile_mass_readout
#print axioms column_axial_weak_momentum
end RobinFull
