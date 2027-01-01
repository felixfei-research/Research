import RobinSmoothSquareGreen
import RobinH1GreenBoundary
import RobinCapsuleSmoothMassEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff InnerProductSpace BigOperators
namespace RobinFull
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2600000
theorem smooth_drift_form (K:CenteredRegion dim) (hd:0<dim) (β:ℝ)
    {f:Point dim→ℝ} (hf:ContDiff ℝ 1 f) (hfc:HasCompactSupport f)
    (F:Fin dim→Point dim→ℝ) (hF:∀ i,ContDiff ℝ 1 (F i)):
    robinActualQ K β (H1SmoothValue K.region f hf)=
      (∫ x,∑ i:Fin dim,(bulkPartial i f x-F i x*f x)^2 ∂BulkMeasure K.region.carrier)+
      (∫ x,(-(∑ i:Fin dim,bulkPartial i (F i) x)-(∑ i:Fin dim,(F i x)^2))*f x^2 ∂BulkMeasure K.region.carrier)+
      (∫ x,(β+∑ i:Fin dim,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x)*f x^2 ∂surfaceMeasure K) := by
  let μ:=BulkMeasure K.region.carrier
  let ν:=surfaceMeasure K
  have hI {g:Point dim→ℝ} (hg:Continuous g):Integrable g μ:=
    (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hg).integrable (by norm_num)
  have hP (i:Fin dim):Continuous (bulkPartial i f):=partial_continuous hf i
  have hD (i:Fin dim):Continuous (bulkPartial i (F i)):=partial_continuous (hF i) i
  have hA (i:Fin dim):Continuous (fun x=>(bulkPartial i f x-F i x*f x)^2):=(hP i |>.sub ((hF i).continuous.mul hf.continuous)).pow 2
  have hB (i:Fin dim):Continuous (fun x=>(-bulkPartial i (F i) x-(F i x)^2)*f x^2):=((hD i).neg.sub ((hF i).continuous.pow 2)).mul (hf.continuous.pow 2)
  have hG (i:Fin dim):Continuous (fun x=>bulkPartial i (F i) x*f x^2+2*F i x*f x*bulkPartial i f x):=(hD i |>.mul (hf.continuous.pow 2)).add (((continuous_const.mul (hF i).continuous).mul hf.continuous).mul (hP i))
  have hν (i:Fin dim):Integrable (fun x=>outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x*f x^2) ν:=by
    have h1:=boundary_test_memLp K i ((hF i).continuous.mul hf.continuous)
    have h2:=surface_cont_memLp K hf.continuous
    apply (h1.integrable_mul h2).congr
    exact ae_of_all _ fun x=>by
      change boundaryTest K i (fun z=>F i z*f z) x*f x=_
      unfold boundaryTest;ring
  have H (i:Fin dim): (∫ x,(bulkPartial i f x)^2 ∂μ)=
      (∫ x,(bulkPartial i f x-F i x*f x)^2 ∂μ)+(∫ x,(-bulkPartial i (F i) x-(F i x)^2)*f x^2 ∂μ)+
      (∫ x,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x*f x^2 ∂ν):=by
    have HG:(∫ x,bulkPartial i (F i) x*f x^2+2*F i x*f x*bulkPartial i f x ∂μ)=(∫ x,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x*f x^2 ∂ν):=smooth_square_green K hd i hf hfc (hF i)
    rw [←HG,←integral_add (hI (hA i)) (hI (hB i))]
    have hAB:Integrable (fun x=>(bulkPartial i f x-F i x*f x)^2+(-bulkPartial i (F i) x-(F i x)^2)*f x^2) μ:=(hI (hA i)).add (hI (hB i))
    rw [←integral_add hAB (hI (hG i))]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by ring
  have hInt:Integrable (fun x=>f x^2) ν:=(surface_cont_memLp K hf.continuous).integrable_sq
  have hSum (x:Point dim):(-(∑ i:Fin dim,bulkPartial i (F i) x)-(∑ i:Fin dim,(F i x)^2))*f x^2=
    ∑ i:Fin dim,(-bulkPartial i (F i) x-(F i x)^2)*f x^2:=by
    rw [←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  rw [cap_smooth_energy]
  unfold gradientSq
  rw [integral_finset_sum _ (fun i hi=>hI ((hP i).pow 2))]
  simp_rw [H]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,integral_finset_sum _ (fun i hi=>hI (hA i))]
  simp_rw [hSum]
  rw [integral_finset_sum _ (fun i hi=>hI (hB i))]
  have hBoundary:(∫ x,(β+∑ i:Fin dim,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x)*f x^2 ∂ν)=
      β*(∫ x,f x^2 ∂ν)+(∑ i:Fin dim,∫ x,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x*f x^2 ∂ν):=by
    rw [←integral_const_mul,←integral_finset_sum _ (fun i hi=>hν i),←integral_add (hInt.const_mul β) (integrable_finset_sum _ (fun i hi=>hν i))]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change (β+∑ i:Fin dim,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x)*f x^2=β*f x^2+∑ i:Fin dim,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x*f x^2
      rw [←Finset.sum_mul];ring
  change _= _+_+ (∫ x,(β+∑ i:Fin dim,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x)*f x^2 ∂ν)
  rw [hBoundary]
  ring
#print axioms smooth_drift_form
end RobinFull
