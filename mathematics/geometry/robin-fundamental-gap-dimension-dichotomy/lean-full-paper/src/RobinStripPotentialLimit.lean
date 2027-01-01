import RobinStripTrialStrong
import RobinVariableMulStrong
import RobinWeakStrongInner
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 5000000
theorem strip_potential_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (E:ℕ→ℝ) (v u:∀ n,H1 (localizedRegion (K n) (β n) (hβ n)))
    {l t C:ℝ} (hC:0≤C) (hg:ℝ→ℝ) (hs:∀ x∉Icc l t,hg x=0)
    (J:Set ℝ) (a b k e₀:ℝ) (Q:ℝ→ℝ) (hQm:Measurable Q)
    (hQL:∀ x∈Icc l t,Tendsto (fun n=>localizedPotential (K n) (β n) (hβ n) x) atTop (𝓝 (Q x)))
    (hE:Tendsto (fun n=>(alignedLocalizationRadius (K n) (β n))^2*(E n-alignedThreshold (K n) (β n))) atTop (𝓝 e₀))
    (hB:∀ n x,x∈Icc l t→|(localizedPotential (K n) (β n) (hβ n) x)-
      (alignedLocalizationRadius (K n) (β n))^2*(E n-alignedThreshold (K n) (β n))|≤C)
    (hS:∀ n x,x∈Icc l t→localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (V W:Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (v n)) atTop (𝓝 V))
    (hW:Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (u n)) atTop (𝓝 W))
    (hVm:(V:Point 2→ℝ)=ᵐ[volume] stripTrialMass J a b k hg)
    (hm:∀ n,(H1Mass (localizedRegion (K n) (β n) (hβ n)) (v n):Point 2→ℝ)=ᵐ[BulkMeasure (localizedRegion (K n) (β n) (hβ n)).carrier]
      localizedModeTrial (K n) (β n) (hβ n) hg) :
    Tendsto (fun n=>∫ z,(alignedLocalizationRadius (K n) (β n))^2*
      (alignedFiberGround (K n) (β n) (localizedAxial (K n) (β n) (hβ n) (euclideanX z))-E n)*
      H1Mass (localizedRegion (K n) (β n) (hβ n)) (v n) z*H1Mass (localizedRegion (K n) (β n) (hβ n)) (u n) z
        ∂BulkMeasure (localizedRegion (K n) (β n) (hβ n)).carrier)
      atTop (𝓝 (∫ z,(Q (euclideanX z)-e₀)*stripTrialMass J a b k hg z*W z)) := by
  let D (n:ℕ):=localizedRegion (K n) (β n) (hβ n)
  let S:Set (Point 2):=euclideanX ⁻¹' Icc l t
  have hSm:MeasurableSet S:=euclideanX_lipschitz.continuous.measurable measurableSet_Icc
  let f (n:ℕ) (z:Point 2):=S.indicator (fun z=>(alignedLocalizationRadius (K n) (β n))^2*
    (alignedFiberGround (K n) (β n) (localizedAxial (K n) (β n) (hβ n) (euclideanX z))-E n)) z
  let g:Point 2→ℝ:=S.indicator (fun z=>Q (euclideanX z)-e₀)
  have hfm (n:ℕ):AEStronglyMeasurable (f n) volume:=by
    have hX:Measurable (fun z:Point 2=>localizedAxial (K n) (β n) (hβ n) (euclideanX z)):=
      (continuous_const.add (continuous_const.mul euclideanX_lipschitz.continuous)).measurable
    exact ((measurable_const.mul (((aligned_fiber_ground_measurable (K n) (β n)).comp hX).sub measurable_const)).indicator hSm).aestronglyMeasurable
  have hgm:AEStronglyMeasurable g volume:=((hQm.comp euclideanX_lipschitz.continuous.measurable).sub measurable_const |>.indicator hSm).aestronglyMeasurable
  have hEq (n:ℕ) (z:Point 2) (hz:z∈S):f n z=localizedPotential (K n) (β n) (hβ n) (euclideanX z)-
      (alignedLocalizationRadius (K n) (β n))^2*(E n-alignedThreshold (K n) (β n)):=by
    unfold f localizedPotential alignedPotential
    rw [indicator_of_mem hz,aligned_ground_eq_mu _ _ (hS n _ hz)]
    ring
  have hFb (n:ℕ):∀ᵐ z ∂(volume:Measure (Point 2)),|f n z|≤C:=ae_of_all _ fun z=>by
    by_cases hz:z∈S
    · rw [hEq n z hz];exact hB n _ hz
    · simp [f,hz,hC]
  have hG:∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>f n z) atTop (𝓝 (g z)):=ae_of_all _ fun z=>by
    by_cases hz:z∈S
    · simp only [hEq _ _ hz,g,indicator_of_mem hz]
      exact (hQL _ hz).sub hE
    · simp [f,g,hz]
  have hGb:∀ᵐ z ∂(volume:Measure (Point 2)),|g z|≤C:=by
    filter_upwards [hG,ae_all_iff.mpr hFb] with z hz hB
    exact le_of_tendsto hz.abs (Eventually.of_forall hB)
  let M (n:ℕ):=robinMulLp volume (f n) (hfm n) C hC (hFb n) (globalH1Mass (D n) (v n))
  let M0:=robinMulLp volume g hgm C hC hGb V
  have hM:Tendsto M atTop (𝓝 M0):=variable_mul_strong volume f g hfm hgm hC hFb hGb hG _ V hV
  have H:=hM.inner hW (𝕜:=ℝ)
  have hRead (n:ℕ):⟪M n,globalH1Mass (D n) (u n)⟫_ℝ=
    ∫ z,(alignedLocalizationRadius (K n) (β n))^2*(alignedFiberGround (K n) (β n) (localizedAxial (K n) (β n) (hβ n) (euclideanX z))-E n)*
      H1Mass (D n) (v n) z*H1Mass (D n) (u n) z ∂BulkMeasure (D n).carrier:=by
    rw [L2.inner_def,←integral_indicator (D n).open_carrier.measurableSet]
    have hM':∀ᵐ z ∂(volume:Measure (Point 2)),z∈(D n).carrier→H1Mass (D n) (v n) z=localizedModeTrial (K n) (β n) (hβ n) hg z:=(ae_restrict_iff' (D n).open_carrier.measurableSet).mp (hm n)
    apply integral_congr_ae
    filter_upwards [robin_mul_ae volume (f n) (hfm n) C hC (hFb n) (globalH1Mass (D n) (v n)),
      zero_extend_ae (D n) (H1Mass (D n) (v n)),zero_extend_ae (D n) (H1Mass (D n) (u n)),hM'] with z hz hv hu hm
    change M n z=f n z*globalH1Mass (D n) (v n) z at hz
    change globalH1Mass (D n) (v n) z=(D n).carrier.indicator (H1Mass (D n) (v n)) z at hv
    change globalH1Mass (D n) (u n) z=(D n).carrier.indicator (H1Mass (D n) (u n)) z at hu
    change (globalH1Mass (D n) (u n) z)*M n z=_
    rw [hz,hv,hu]
    by_cases hZ:z∈(D n).carrier
    · rw [indicator_of_mem hZ,indicator_of_mem hZ,indicator_of_mem hZ]
      by_cases hX:z∈S
      · unfold f
        rw [indicator_of_mem hX]
        try simp only [RCLike.inner_apply,star_trivial]
        ring
      · have h0:H1Mass (D n) (v n) z=0:=by rw [hm hZ];change hg (euclideanX z)*_ =0;rw [hs _ hX,zero_mul]
        simp only [h0,mul_zero,zero_mul,RCLike.inner_apply,star_trivial]
    · simp only [indicator_of_notMem hZ,mul_zero,zero_mul,RCLike.inner_apply,star_trivial]
  have hRead0:⟪M0,W⟫_ℝ=∫ z,(Q (euclideanX z)-e₀)*stripTrialMass J a b k hg z*W z:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [robin_mul_ae volume g hgm C hC hGb V,hVm] with z hz hv
    change M0 z=g z*V z at hz
    change W z*M0 z=_
    rw [hz,hv]
    by_cases hX:z∈S
    · unfold g
      rw [indicator_of_mem hX]
      try simp only [RCLike.inner_apply,star_trivial]
      ring
    · have h0:stripTrialMass J a b k hg z=0:=by
        by_cases hZ:z∈limitStrip J a b <;> simp [stripTrialMass,hZ,hs _ hX]
      simp only [h0,mul_zero,zero_mul,RCLike.inner_apply,star_trivial]
  rw [←hRead0]
  exact H.congr hRead
#print axioms strip_potential_limit
end RobinFull
