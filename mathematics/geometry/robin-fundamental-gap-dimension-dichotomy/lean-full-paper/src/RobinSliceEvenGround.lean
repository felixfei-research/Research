import RobinSliceRiccati
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 850000
theorem evenRoot_nonneg_spec {η : ℝ} (hη : 0≤η) :
    evenRoot η∈Ico 0 (π/2) ∧ evenCurve (evenRoot η)=η := by
  rcases hη.eq_or_lt with h|h
  · rw [←h,evenRoot_zero,evenCurve_zero]
    exact ⟨⟨le_rfl,by positivity⟩,rfl⟩
  · obtain ⟨hR,hE⟩:=evenRoot_pos_spec h
    exact ⟨⟨hR.1.le,hR.2⟩,hE⟩
theorem slice_tan_riccati (k x : ℝ) (h : cos (k*x)≠0) :
    HasDerivAt (fun t=> -k*tan (k*t)) (-(k^2)-(-k*tan (k*x))^2) x := by
  have hD : HasDerivAt (fun t : ℝ=>k*t) k x := by simpa using (hasDerivAt_id x).const_mul k
  have H := (hD.sin.div hD.cos h).const_mul (-k)
  convert H using 1
  · funext t; rw [tan_eq_sin_div_cos]; rfl
  · rw [tan_eq_sin_div_cos]
    field_simp
    nlinarith [sin_sq_add_cos_sq (k*x)]
theorem slice_even_ground_lower {a β : ℝ} (ha : 0<a) (hβ : 0≤β)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    ((evenRoot (a*β)/a)^2)*sliceMass (-a) a f≤sliceRobinForm (-a) a β f := by
  let k:=evenRoot (a*β)/a
  obtain ⟨hr,hEq⟩:=evenRoot_nonneg_spec (mul_nonneg ha.le hβ)
  have hk : 0≤k:=div_nonneg hr.1 ha.le
  have hka : k*a=evenRoot (a*β):=div_mul_cancel₀ _ ha.ne'
  have hcos (x : ℝ) (hx : x∈Icc (-a) a) : 0<cos (k*x) := by
    apply cos_pos_of_mem_Ioo
    have hp : k*x≤k*a:=mul_le_mul_of_nonneg_left hx.2 hk
    have hn : k*(-a)≤k*x:=mul_le_mul_of_nonneg_left hx.1 hk
    rw [mul_neg,hka] at hn
    rw [hka] at hp
    exact ⟨by linarith [hr.2],hp.trans_lt hr.2⟩
  let r:=fun x=> -k*tan (k*x)
  have hR : ContinuousOn r (Icc (-a) a) := by
    apply continuousOn_const.mul
    exact continuousOn_tan.comp (continuous_const.mul continuous_id).continuousOn (fun x hx=> (hcos x hx).ne')
  have H:=slice_riccati_lower (by linarith : -a≤a) f r hf hR (fun x hx=>slice_tan_riccati k x (hcos x hx).ne')
  have hEnd : r a= -β := by
    unfold r
    rw [hka]
    change evenRoot (a*β)*tan (evenRoot (a*β))=a*β at hEq
    unfold k
    field_simp
    linarith [hEq]
  have hStart : r (-a)=β := by
    unfold r
    rw [mul_neg,tan_neg]
    have H : -k*tan (k*a)= -β:=hEnd
    linarith
  rw [hEnd,hStart] at H
  unfold sliceRobinForm
  linarith
#print axioms evenRoot_nonneg_spec
#print axioms slice_tan_riccati
#print axioms slice_even_ground_lower
end RobinFull
