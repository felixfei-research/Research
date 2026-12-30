import ASEP1DGridStopTime
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 400000
theorem meshStop_generatorBound_eventually {β:Type*} (f:NNReal→β) (P:β→Prop) (T:NNReal)
    (hL:∀v:NNReal,0<v→∃b,leftConstantAt f v b)
    (hR:∀v:NNReal,∃r:NNReal,v<r∧∀w:NNReal,v≤w→w<r→f w=f v)
    (g:ℝ→ℝ) (hM:Measurable g) (M c:ℝ) (hM0:0≤M) (hc:0≤c)
    (hB:∀v,|g v|≤M) (hG:∀v:ℝ,0≤v→v≤T→P (f v.toNNReal)→g v≤ -c):
    ∀ᶠn:ℕ in atTop,
      (∫v in 0..(meshStopTime (fun _:Unit=>f) P T n () :ℝ),g v)+c*(meshStopTime (fun _:Unit=>f) P T n ():ℝ)≤
        (M+c)*(rankMeshWidth 0 T n:ℝ):=by
  filter_upwards [locallyRegular_gridGood_eventually f T hL hR P] with n hGood
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  let good:=fun i (_:Unit)=>P (f (τ i))
  let k:=gridStop good (n+1) ()
  have hk:k≤n+1:=gridStop_le good (n+1) ()
  have hτ:Monotone τ:=by intro a b hab;unfold τ rankMeshTime;gcongr
  have hT(i:ℕ)(hi:i≤n+1):τ i≤T:=(hτ hi).trans (le_of_eq (rankMeshTime_end 0 T (zero_le _) n))
  have hs:∀i,IntervalIntegrable (fun v=>g v+c) volume (τ i:ℝ) (τ (i+1):ℝ):=by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ _)))]
    apply Integrable.of_bound (hM.add measurable_const).stronglyMeasurable.aestronglyMeasurable (M+c)
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (abs_add_le _ _).trans (add_le_add (hB v) (by rw [abs_of_nonneg hc]))
  have hgs:∀i,IntervalIntegrable g volume (τ i:ℝ) (τ (i+1):ℝ):=by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ _)))]
    apply Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable M
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hB v
  have hτ0:τ 0=0:=by simp [τ,rankMeshTime]
  change (∫v in 0..(τ k:ℝ),g v)+c*(τ k:ℝ)≤_
  have hI:IntervalIntegrable g volume (0:ℝ) (τ k:ℝ):=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    apply Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable M
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hB v
  have he:(∫v in 0..(τ k:ℝ),g v)+c*(τ k:ℝ)=∫v in 0..(τ k:ℝ),(g v+c):=by
    rw [intervalIntegral.integral_add hI intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (τ k:ℝ) c]
  have hsum:=gridStopPrefix_integral (fun v=>g v+c) (fun i=>(τ i:ℝ)) (fun i j hij=>NNReal.coe_le_coe.mpr (hτ hij)) hs k
  change _=∫v in (τ 0:ℝ)..(τ k:ℝ),g v+c at hsum
  rw [hτ0,NNReal.coe_zero] at hsum
  rw [he,←hsum]
  by_cases h0:k=0
  · simp only [h0,Finset.range_zero,Finset.sum_empty]
    positivity
  · have hkpos:0<k:=Nat.pos_of_ne_zero h0
    have hlast:k-1∈Finset.range k:=Finset.mem_range.mpr (by omega)
    rw [←Finset.sum_erase_add _ _ hlast]
    have hbefore:∑i∈(Finset.range k).erase (k-1),(∫v in (τ i:ℝ)..(τ (i+1):ℝ),g v+c)≤0:=by
      apply Finset.sum_nonpos
      intro i hi
      have hi':i+1<k:=by have H:=Finset.mem_erase.mp hi;have H':=Finset.mem_range.mp H.2;omega
      have H:=((gridStop_alive_iff good (n+1) (i+1) () (hi'.trans_le hk)).mp hi')
      have hiN:i<n+1:=by omega
      have hp:∀v:NNReal,τ i≤v→v≤τ (i+1)→P (f v):=hGood i hiN (H i (by omega)) (H (i+1) le_rfl)
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ _)))]
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have h0v:0≤v:=(show 0≤(τ i:ℝ) by positivity).trans hv.1.le
      have h1v:v≤T:=hv.2.trans (NNReal.coe_le_coe.mpr (hT _ (hi'.le.trans hk)))
      have hP:P (f v.toNNReal):=hp _ (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ h0v];exact hv.1.le)) (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ h0v];exact hv.2))
      change g v+c≤0
      linarith [hG v h0v h1v hP]
    have hlastB:(∫v in (τ (k-1):ℝ)..(τ (k-1+1):ℝ),g v+c)≤(M+c)*(d:ℝ):=by
      have HM:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>g v+c) (a:=(τ (k-1):ℝ)) (b:=(τ (k-1+1):ℝ)) (C:=M+c) (fun v hv=>by rw [Real.norm_eq_abs];exact (abs_add_le _ _).trans (add_le_add (hB v) (by rw [abs_of_nonneg hc])))
      have hd:((τ (k-1+1):NNReal):ℝ)-(τ (k-1):ℝ)=d:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left]
      rw [hd,abs_of_nonneg (by positivity)] at HM
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using HM)
    linarith
#print axioms meshStop_generatorBound_eventually
end
end ASEP1D
