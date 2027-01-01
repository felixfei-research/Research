import RobinColumnGlobalODE
import RobinColumnWronskian
import RobinScalarODEProportion
import RobinContinuousOnAE
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem column_ode_mass_dependent (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (u v : H1 K)
    (hU : H1Mass K u=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K u (euclideanX z))
    (hV : H1Mass K v=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K v (euclideanX z))
    (b E : ℝ)
    (hPu : IntervalWeakDerivative (Ioo (0:ℝ) 1) (columnMomentum K u)
        (fun x=>(2*b-E*columnHeight K x)*columnProfile K u x))
    (hPv : IntervalWeakDerivative (Ioo (0:ℝ) 1) (columnMomentum K v)
        (fun x=>(2*b-E*columnHeight K x)*columnProfile K v x))
    (hW : ∀ᵐ x ∂(volume:Measure ℝ),columnProfile K u x*columnMomentum K v x-columnProfile K v x*columnMomentum K u x=0)
    (hn : H1Mass K u≠0) :
    ∃ k : ℝ,H1Mass K v=k • H1Mass K u := by
  obtain ⟨F,P,hFc,hPc,hFa,hPa,hFP⟩:=column_global_ODE D K h u hU b E hPu
  obtain ⟨G,Q,hGc,hQc,hGa,hQa,hGQ⟩:=column_global_ODE D K h v hV b E hPv
  let I:=Ioo (0:ℝ) 1
  let H:=columnHeight K
  have hH (t:ℝ) (ht:t∈I) : 0<H t:=by
    change 0<planarSliceIntegral K (fun _=>1) t
    rw [(bounded_limit_width D K h ht).1]; exact (bounded_limit_width D K h ht).2
  have hHC : ContinuousOn H I:=fun t ht=>(column_height_continuousAt D K h ht).continuousWithinAt
  let A (t:ℝ):=1/H t
  let B (t:ℝ):=2*b-E*H t
  have hA : ContinuousOn A I:=continuousOn_const.div hHC (fun t ht=>(hH t ht).ne')
  have hB : ContinuousOn B I:=continuousOn_const.sub (continuousOn_const.mul hHC)
  have hf (t:ℝ) (ht:t∈I):HasDerivAt F (A t*P t) t:=by
    convert (hFP t ht).1 using 1; simp [A,H,div_eq_mul_inv,mul_comm]
  have hg (t:ℝ) (ht:t∈I):HasDerivAt G (A t*Q t) t:=by
    convert (hGQ t ht).1 using 1; simp [A,H,div_eq_mul_inv,mul_comm]
  have hDet : ∀ t∈I,F t*Q t-G t*P t=0 := by
    apply continuousOn_ae_zero_open isOpen_Ioo ((hFc.mul hQc).sub (hGc.mul hPc))
    filter_upwards [hFa,hPa,hGa,hQa,ae_restrict_of_ae hW] with t h1 h2 h3 h4 h5
    rwa [h1,h2,h3,h4] at h5
  have hN : ∃ t∈I,F t≠0 := by
    by_contra! h0
    apply hn
    apply Lp.ext
    have hFA : ∀ᵐ x ∂(volume:Measure ℝ),x∈I→columnProfile K u x=F x:=
      (ae_restrict_iff' measurableSet_Ioo).mp hFa
    filter_upwards [hU,planar_axial_ae_global K hFA,ae_restrict_mem K.open_carrier.measurableSet,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=BulkMeasure K.carrier)] with z hz hFa' hZ h0'
    have hX := ((bounded_thin_limit_box D K h).1 z hZ).1
    exact hz.trans ((hFa' hX).trans ((h0 _ hX).trans h0'.symm))
  obtain ⟨x,hx,hxN⟩:=hN
  obtain ⟨k,hk⟩:=real_pair_ode_proportion hA hB hf (fun t ht=>(hFP t ht).2) hg
    (fun t ht=>(hGQ t ht).2) hx (Or.inl hxN) (hDet x hx)
  refine ⟨k,Lp.ext ?_⟩
  have hFA : ∀ᵐ x ∂(volume:Measure ℝ),x∈I→columnProfile K u x=F x:=
    (ae_restrict_iff' measurableSet_Ioo).mp hFa
  have hGA : ∀ᵐ x ∂(volume:Measure ℝ),x∈I→columnProfile K v x=G x:=
    (ae_restrict_iff' measurableSet_Ioo).mp hGa
  filter_upwards [hU,hV,planar_axial_ae_global K hFA,planar_axial_ae_global K hGA,
    ae_restrict_mem K.open_carrier.measurableSet,Lp.coeFn_smul k (H1Mass K u)] with z hu hv hfa hga hz hsm
  have hX := ((bounded_thin_limit_box D K h).1 z hz).1
  rw [hv,hga hX,(hk _ hX).1,hsm]
  change k*F (euclideanX z)=k*H1Mass K u z
  rw [hu,hfa hX]
#print axioms column_ode_mass_dependent
end RobinFull
