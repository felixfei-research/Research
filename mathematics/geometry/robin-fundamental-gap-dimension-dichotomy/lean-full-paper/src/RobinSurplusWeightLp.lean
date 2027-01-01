import RobinSurplusWeightBounds
import RobinBoundedLimitL2
import RobinIntervalWeightNorm
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1500000
theorem localized_surplus_weight_L2 (K:DiameterAlignedBody) {β l t C G:ℝ} (hβ:0<β) (hlt:l≤t) (hC:0≤C) (hG:0≤G)
    (i:Fin 2) {g:ℝ→ℝ} (hg:Measurable g) (hGb:∀ x,|g x|≤G)
    (hSupp:∀ x∉Icc l t,g x=0)
    (hW:∀ x∈Icc l t,1/2≤localizedWidth K β hβ x)
    (hSlope:∀ᵐ x ∂(volume:Measure ℝ),x∈Icc l t→|localizedGraphSlope K β hβ i x|≤C):
    ∃ h:MemLp (localizedSurplusWeight K β hβ i g) 2 volume,
      ‖h.toLp (localizedSurplusWeight K β hβ i g)‖≤(C^2/2*G*sqrt (t-l))*(β*alignedThickness K) ∧
      ‖h.toLp (localizedSurplusWeight K β hβ i g)‖≤(C^2/2*G*sqrt (t-l))*(4*(1+π/2)) := by
  let f:=localizedSurplusWeight K β hβ i g
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  have hf:Measurable f:=localized_surplus_weight_measurable K hβ i hg
  have hZ:∀ x∉Icc l t,f x=0:=by
    intro x hx
    by_cases h:x∈localizedProjection K β hβ <;> simp [f,localizedSurplusWeight,h,hSupp x hx]
  have H:∀ᵐ x ∂(volume:Measure ℝ),|f x|≤(C^2/2*G)*(β*alignedThickness K) ∧ |f x|≤(C^2/2*G)*(4*(1+π/2)):=by
    filter_upwards [hSlope] with x hx
    by_cases hX:x∈Icc l t
    · exact localized_surplus_weight_bounds K hβ i hC hG (hGb x) (hW x hX) (hx hX)
    · rw [hZ x hX,abs_zero];exact ⟨by positivity,by positivity⟩
  obtain ⟨h1,hN1⟩:=interval_weight_memLp_norm hf hlt (show 0≤(C^2/2*G)*(β*alignedThickness K) by positivity)
    (H.mono fun _ h=>h.1) (ae_of_all _ hZ)
  obtain ⟨h2,hN2⟩:=interval_weight_memLp_norm hf hlt (show 0≤(C^2/2*G)*(4*(1+π/2)) by positivity)
    (H.mono fun _ h=>h.2) (ae_of_all _ hZ)
  refine ⟨h1,?_,?_⟩
  · convert hN1 using 1 <;> ring
  · convert hN2 using 1 <;> ring
theorem localized_surplus_weights_finite_strong (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (i:Fin 2) {l t C G p a:ℝ} (hlt:l≤t) (hC:0≤C) (hG:0≤G)
    {g:ℝ→ℝ} (hg:Measurable g) (hgL:MemLp g 2 volume) (hGb:∀ x,|g x|≤G) (hSupp:∀ x∉Icc l t,g x=0)
    (hP:Tendsto (fun n=>β n*alignedThickness (K n)) atTop (𝓝 p))
    (hρ:Tendsto (fun n=>alignedThickness (K n)/alignedLocalizationRadius (K n) (β n)) atTop (𝓝 0))
    (hD:∀ᵐ x ∂(volume:Measure ℝ),x∈Icc l t→Tendsto (fun n=>localizedGraphSlope (K n) (β n) (hβ n) i x) atTop (𝓝 a))
    (hW:∀ n x,x∈Icc l t→1/2≤localizedWidth (K n) (β n) (hβ n) x)
    (hWLim:∀ x∈Icc l t,Tendsto (fun n=>localizedWidth (K n) (β n) (hβ n) x) atTop (𝓝 1))
    (hS:∀ x∈Icc l t,∀ᶠ n in atTop,x∈localizedProjection (K n) (β n) (hβ n))
    (hSlope:∀ n,∀ᵐ x ∂(volume:Measure ℝ),x∈Icc l t→|localizedGraphSlope (K n) (β n) (hβ n) i x|≤C):
    ∃ B:ℕ→Lp ℝ 2 (volume:Measure ℝ),
      (∀ n,(B n:ℝ→ℝ)=ᵐ[volume] localizedSurplusWeight (K n) (β n) (hβ n) i g) ∧
      Tendsto B atTop (𝓝 ((p*(a^2/2)*cos (evenRoot (p/2)))•hgL.toLp g)) := by
  let f (n:ℕ):=localizedSurplusWeight (K n) (β n) (hβ n) i g
  let b:=p*(a^2/2)*cos (evenRoot (p/2))
  have hM (n:ℕ):MemLp (f n) 2 volume:= (localized_surplus_weight_L2 (K n) (hβ n) hlt hC hG i hg hGb hSupp (hW n) (hSlope n)).choose
  let B (n:ℕ):=(hM n).toLp (f n)
  have hB (n:ℕ):(B n:ℝ→ℝ)=ᵐ[volume] f n:=(hM n).coeFn_toLp
  have hZ (n:ℕ) (x:ℝ) (hx:x∉Icc l t):f n x=0:=by
    by_cases h:x∈localizedProjection (K n) (β n) (hβ n) <;> simp [f,localizedSurplusWeight,h,hSupp x hx]
  have hT:∀ᵐ x ∂(volume:Measure ℝ),Tendsto (fun n=>f n x) atTop (𝓝 (b*g x)):=by
    filter_upwards [hD] with x hx
    by_cases hX:x∈Icc l t
    · exact localized_surplus_weight_finite_limit K β hβ i g x a p hP hρ (hx hX) (hWLim x hX) (hS x hX)
    · rw [hSupp x hX,mul_zero]
      exact tendsto_const_nhds.congr fun n=>(hZ n x hX).symm
  have hAE:∀ᵐ x ∂(volume:Measure ℝ),Tendsto (fun n=>B n x) atTop (𝓝 (b*g x)):=by
    filter_upwards [hT,ae_all_iff.mpr hB] with x hx hB
    exact hx.congr (fun n=>(hB n).symm)
  have hBound (n:ℕ):∀ᵐ x ∂(volume:Measure ℝ),|B n x|≤(C^2/2*G)*(4*(1+π/2)) ∧ (x∉Icc l t→B n x=0):=by
    filter_upwards [hB n,hSlope n] with x hx hs
    change B n x=f n x at hx
    rw [hx]
    by_cases hX:x∈Icc l t
    · exact ⟨(localized_surplus_weight_bounds (K n) (hβ n) i hC hG (hGb x) (hW n x hX) (hs hX)).2,fun H=>False.elim (H hX)⟩
    · rw [hZ n x hX,abs_zero]
      exact ⟨by positivity,fun _=>rfl⟩
  obtain ⟨b0,hb0,hBT⟩:=bounded_limit_L2 volume measurableSet_Icc isCompact_Icc.measure_lt_top B
    (measurable_const.mul hg).aestronglyMeasurable (show 0≤(C^2/2*G)*(4*(1+π/2)) by positivity) hBound hAE
  have he:b0=b•hgL.toLp g:=by
    apply Lp.ext
    filter_upwards [hb0,Lp.coeFn_smul b (hgL.toLp g),hgL.coeFn_toLp] with x hx hS hg
    rw [hx,hS]
    change b*g x=b*(hgL.toLp g x)
    rw [hg]
  rw [he] at hBT
  exact ⟨B,hB,hBT⟩
#print axioms localized_surplus_weight_L2
#print axioms localized_surplus_weights_finite_strong
end RobinFull
