import OverhauserFockLimit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace OverhauserActual

lemma choose_tangent_U {Λ : ℝ} (hΛ : Real.pi*Real.sqrt Real.pi<Λ) :
    ∃ U : ℝ, 0<U ∧ Real.pi^3<4*U^2 ∧ 2*U<Λ := by
  let q := Real.pi*Real.sqrt Real.pi
  have hq : 0<q := by dsimp [q]; positivity
  refine ⟨(q+Λ)/4,by linarith,?_,by linarith⟩
  have hsq : q^2=Real.pi^3 := by
    dsimp [q]; rw [mul_pow,Real.sq_sqrt Real.pi_pos.le]; ring
  have hs : q<(q+Λ)/2 := by linarith
  have hs₂ := (sq_lt_sq₀ hq.le (hq.trans hs).le).2 hs
  nlinarith only [hsq,hs₂]

/-- At fixed U the explicit finite disk remainder and the actual soft
occupation error both go to zero; a strict interior Green trial remains
strict. -/
theorem eventually_strict_normalized_margin {U : ℝ} (u : ℝ→ℝ) {M : ℝ}
    (hTrial : Real.pi*normSq U u < quadratic U u)
    (η : ℝ→ℝ) (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 4*(1+η ε)*normSq U u <
      (4/Real.pi)*(1-η ε)^2*(quadratic U u-ε*M*(firstMass U u)^2) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto (fun ε => 4*(1+η ε)*normSq U u) (𝓝[>] 0) (𝓝 (4*normSq U u)) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add hη).const_mul (4:ℝ)).mul_const (normSq U u)
  have hb : Tendsto (fun ε => (4/Real.pi)*(1-η ε)^2*
      (quadratic U u-ε*M*(firstMass U u)^2)) (𝓝[>] 0) (𝓝 ((4/Real.pi)*quadratic U u)) := by
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).sub hη).pow 2).const_mul (4/Real.pi)).mul
      ((tendsto_const_nhds (x:=quadratic U u)).sub ((ht.mul_const M).mul_const ((firstMass U u)^2)))
  have hh : 4*normSq U u < (4/Real.pi)*quadratic U u := by
    have h := mul_lt_mul_of_pos_left hTrial (show 0<4/Real.pi by positivity)
    field_simp at h ⊢
    nlinarith only [h]
  exact ha.eventually_lt hb hh

/-- This interface records the exact finite-temperature tangent momenta,
ordinary Fock dispersion and the physical first two variational terms.
The row bounds below are at the level of occupations and scales, not
predetermined energy gain. -/
structure PhysicalTangentReadout (U : ℝ) (u : ℝ→ℝ) (ε τ : ℝ) (hom full : ℝ) where
  energy₁ : Bool→ℝ→ℝ
  energy₂ : Bool→ℝ→ℝ
  chemical : ℝ
  occ : Bool→ℝ→ℝ
  slope : Bool→ℝ→ℝ
  occDefinition : ∀ s x, occ s x=|(1+Real.exp ((energy₁ s x-chemical)/τ))⁻¹ -
    (1+Real.exp ((energy₂ s x-chemical)/τ))⁻¹|
  slopeDefinition : ∀ s x, slope s x =
    |energy₂ s x-energy₁ s x|/(2*|tangentSeparation U x ε s|)
  K : Bool→Bool→ℝ→ℝ→ℝ
  physicalKernel : ∀ s t x y, K s t x y =
    diskCoulomb (Real.exp (-U/ε)) |tangentSeparation U x ε s-tangentSeparation U y ε t|
  angularPolar : ∀ d>0, let r := Real.exp (-U/ε)
    diskCoulomb r d=2*Real.pi*(∫ t in (0:ℝ)..2*r,t/(d^2+t^2)*overlapFraction r t)
  angularIntegrable : ∀ d>0, let r := Real.exp (-U/ε)
    IntervalIntegrable (fun t => t/(d^2+t^2)*overlapFraction r t) volume 0 (2*r)
  integrableCost : ∀ s, Integrable (fun x => 2*occ s x*slope s x*(u x)^2) (Jmeasure U)
  integrableExchange : ∀ s t, ∀ᵐ x ∂Jmeasure U,
    Integrable (fun y => occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y) (Jmeasure U)
  integrableExchangeOuter : ∀ s t, Integrable (fun x => ∫ y,
      occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y ∂Jmeasure U) (Jmeasure U)
  trialEnergy : ℝ→ℝ
  physicalScale : ℝ
  positiveScale : 0<physicalScale
  trialAdmissible : ∀ᶠ t in 𝓝[≠] (0:ℝ), full≤trialEnergy t
  diagRemainder : ℝ→ℝ
  diagBound : ∃ M≥0, ∀ᶠ t in 𝓝[≠] (0:ℝ), |diagRemainder t|≤M
  exactEnergy : ∀ᶠ t in 𝓝[≠] (0:ℝ), trialEnergy t-hom =
    physicalScale*(t^2*(rotatedCost U ε u occ slope t-rotatedGain U ε u occ K t)+t^4*diagRemainder t)
  integrableExchangeProduct : ∀ s t,
    Integrable (exchangeCore ε u occ K s t) ((Jmeasure U).prod (Jmeasure U))

theorem PhysicalTangentReadout.fockExpansion {U ε τ hom full : ℝ} {u : ℝ→ℝ}
    (P : PhysicalTangentReadout U u ε τ hom full) (hu : Measurable u) :
    Tendsto (fun t => (P.trialEnergy t-hom)/t^2) (𝓝[≠] 0)
      (𝓝 (P.physicalScale*(linearCost U u P.occ P.slope-exchangeGain U ε u P.occ P.K))) := by
  obtain ⟨M,hM,hb⟩ := P.diagBound
  have idlim : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝 0) := by simpa using idlim.pow 2
  have hz : Tendsto (fun t => t^2*P.diagRemainder t) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun t => t^2*(-M)) (𝓝[≠] 0) (𝓝 0) from by simpa using hsq.mul_const (-M))
      (show Tendsto (fun t => t^2*M) (𝓝[≠] 0) (𝓝 0) from by simpa using hsq.mul_const M)
    · filter_upwards [hb] with x hx
      exact mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (sq_nonneg _)
    · filter_upwards [hb] with x hx
      exact mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (sq_nonneg _)
  have hC := rotated_cost_tendsto U ε u hu P.occ P.slope P.integrableCost
  have hX := rotated_gain_tendsto U ε u hu P.occ P.K P.integrableExchangeProduct
  have hh := ((hC.sub hX).add hz).const_mul P.physicalScale
  simp only [add_zero] at hh
  apply hh.congr'
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℝ), t≠0 := self_mem_nhdsWithin
  filter_upwards [P.exactEnergy,hn] with t ht hne
  rw [ht]
  field_simp

theorem actual_tangent_trial_strict_gain
    {U : ℝ} (hU : 0<U) (u : ℝ→ℝ) (hum : Measurable u) (hTrial : Real.pi*normSq U u < quadratic U u)
    (hu : 0≤ᵐ[Jmeasure U] u)
    (hU₁ : Integrable u (Jmeasure U)) (hU₂ : Integrable (fun x => (u x)^2) (Jmeasure U))
    (hIn : ∀ᵐ x ∂Jmeasure U, Integrable (fun y => min x y*u y) (Jmeasure U))
    (hOut : Integrable (fun x => u x*green U u x) (Jmeasure U))
    (Λ : ℝ) (η : ℝ→ℝ) (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hηn : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0≤η ε)
    (hom full : ℝ→ℝ→ℝ)
    (physical : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ τ, 0<τ → τ≤Real.exp (-Λ/ε) →
      ∃ P : PhysicalTangentReadout U u ε τ (hom (ε^2) τ) (full (ε^2) τ),
       (∀ s, ∀ᵐ x ∂Jmeasure U, u x≠0 → 1-η ε≤P.occ s x ∧ P.occ s x≤1) ∧
       (∀ s, ∀ᵐ x ∂Jmeasure U, u x≠0 → P.slope s x≤1+η ε)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ τ, 0<τ → τ≤Real.exp (-Λ/ε) →
      full (ε^2) τ<hom (ε^2) τ := by
  have margin := eventually_strict_normalized_margin u (M:=1+Real.log 2) hTrial η hη
  have vη := (tendsto_order.mp hη).2 1 (by norm_num)
  filter_upwards [margin,vη,hηn,physical,self_mem_nhdsWithin] with ε hmg hη₁ hη₀ hph hε τ hτ ht
  change 0<ε at hε
  obtain ⟨P,hOcc,hSlope⟩ := hph τ hτ ht
  have pOcc (s : Bool) : ∀ᵐ x ∂Jmeasure U, u x≠0 → 0≤P.occ s x ∧ P.occ s x≤1 := (hOcc s).mono fun _ hx hn => ⟨(show 0≤1-η ε by linarith).trans (hx hn).1,(hx hn).2⟩
  have cost := cost_bound_of_occupations hU hη₀ u P.occ P.slope pOcc hSlope P.integrableCost hU₂
  have kernelEstimate (s t : Bool) : ∀ᵐ x ∂Jmeasure U, ∀ᵐ y ∂Jmeasure U,
      0≤P.K s t x y ∧ min x y-ε*(1+Real.log 2)≤ε/(2*Real.pi)*P.K s t x y := by
    apply Filter.Eventually.of_forall
    intro x
    have hAE : ∀ᵐ y ∂Jmeasure U, y≠x := by
      have h : (Jmeasure U) ({x}:Set ℝ)=0 := le_antisymm ((Measure.restrict_le_self (μ:=volume) (s:=Ioc 0 U)) _ |>.trans (le_of_eq (measure_singleton x))) bot_le
      simpa [ae_iff] using h
    filter_upwards [hAE] with y hy
    let δ := |tangentSeparation U x ε s-tangentSeparation U y ε t|
    have hpδ : 0<δ := abs_pos.mpr (sub_ne_zero.mpr (distinct_of_distinct_tangent_coordinate hε (Ne.symm hy) s t))
    rw [P.physicalKernel]
    exact actual_tangent_disk_normalized hε hU s t (Ne.symm hy)
      (P.angularPolar δ hpδ) (P.angularIntegrable δ hpδ)
  have gain := exchange_bound_of_kernel hU hε hη₀ hη₁.le u P.occ P.K
    (fun s => (hOcc s).mono fun _ h hz => (h hz).1) hu kernelEstimate
    P.integrableExchange P.integrableExchangeOuter hU₁ hIn hOut
  have hs : linearCost U u P.occ P.slope < exchangeGain U ε u P.occ P.K :=
    cost.trans_lt (hmg.trans_le gain)
  have hNeg : P.physicalScale*(linearCost U u P.occ P.slope-exchangeGain U ε u P.occ P.K)<0 :=
    mul_neg_of_pos_of_neg P.positiveScale (sub_neg.mpr hs)
  have hEvt := (tendsto_order.mp (P.fockExpansion hum)).2 0 hNeg
  have hNZ : ∀ᶠ t in 𝓝[≠] (0:ℝ), t≠0 := self_mem_nhdsWithin
  obtain ⟨t,htn,ha,hn⟩ := (hEvt.and (P.trialAdmissible.and hNZ)).exists
  exact ha.trans_lt (sub_neg.mp (by simpa using (div_lt_iff₀ (sq_pos_of_ne_zero hn)).mp htn))

end OverhauserActual

namespace OverhauserActual

lemma cut_nonnegative_ae {U : ℝ} (hU : 0<U) (n : ℕ) :
    0≤ᵐ[Jmeasure U] cut U n := by
  unfold Jmeasure
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  by_cases ht : x∈Icc ((n+1:ℝ)⁻¹) (U-(n+1:ℝ)⁻¹)
  · rw [cut,indicator_of_mem ht,tangentSine]
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (kpos hU).le hx.1.le
    · have h := mul_le_mul_of_nonneg_left hx.2 (kpos hU).le
      rw [k_end hU] at h
      exact h.trans (by linarith [Real.pi_pos])
  · simp [cut,indicator_of_notMem ht]

lemma cut_integrals {U : ℝ} (hU : 0<U) (n : ℕ) :
    Integrable (cut U n) (Jmeasure U) ∧
    Integrable (fun x=> (cut U n x)^2) (Jmeasure U) ∧
    (∀ᵐ x ∂Jmeasure U, Integrable (fun y=>min x y*cut U n y) (Jmeasure U)) ∧
    Integrable (fun x=>cut U n x*green U (cut U n) x) (Jmeasure U) := by
  have normBound : ∀ x, ‖cut U n x‖≤1 := fun x => cut_abs U n x
  have hmu : IsFiniteMeasure (Jmeasure U) := by unfold Jmeasure; infer_instance
  refine ⟨(integrable_const (μ:=Jmeasure U) (1:ℝ)).mono'
    (cut_meas U n).aestronglyMeasurable (Filter.Eventually.of_forall normBound), ?_, ?_, ?_⟩
  · refine (integrable_const (μ:=Jmeasure U) (1:ℝ)).mono'
      ((cut_meas U n).pow_const _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (cut_abs U n x))
  · unfold Jmeasure
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    refine (integrable_const (μ:=volume.restrict (Ioc (0:ℝ) U)) U).mono'
      ((show Measurable (fun y : ℝ=>min x y) by fun_prop).mul (cut_meas U n)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_min hx.1.le hy.1.le)]
    exact (mul_le_mul_of_nonneg_left (cut_abs U n y) (le_min hx.1.le hy.1.le)).trans
      (by simpa using (min_le_left x y).trans hx.2)
  · refine (integrable_const (μ:=Jmeasure U) (U*U)).mono'
      ((cut_meas U n).mul (cut_green_meas hU n)).aestronglyMeasurable ?_
    unfold Jmeasure
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (cut_abs U n x) (cut_green_abs hU n hx) (abs_nonneg _) zero_le_one).trans (by simp)

/-- Positive-gain half of the threshold mechanism. The finite physical
readout is a premise only at the raw rotation/Fock expansion and local
occupation/slope levels; the tangent mode and the exchange-versus-cost
comparison are derived. -/
theorem actual_superthreshold_tangent_gain
    (Λ : ℝ) (hΛ : Real.pi*Real.sqrt Real.pi < Λ) (hom full : ℝ→ℝ→ℝ)
    (physical : ∀ U n, 0<U → 2*U<Λ →
     ∃ η : ℝ→ℝ, Tendsto η (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ ε in 𝓝[>] (0:ℝ), 0≤η ε) ∧
       (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ τ, 0<τ → τ≤Real.exp (-Λ/ε) →
         ∃ P : PhysicalTangentReadout U (cut U n) ε τ (hom (ε^2) τ) (full (ε^2) τ),
          (∀ s, ∀ᵐ x ∂Jmeasure U, cut U n x≠0 → 1-η ε≤P.occ s x ∧ P.occ s x≤1) ∧
          (∀ s, ∀ᵐ x ∂Jmeasure U, cut U n x≠0 → P.slope s x≤1+η ε))) :
    ∃ g₀>0, ∀ g τ, 0<g → g<g₀ → 0<τ → τ≤Real.exp (-Λ/Real.sqrt g) →
      full g τ<hom g τ := by
  obtain ⟨U,hU,hπ,hΛU⟩ := choose_tangent_U hΛ
  obtain ⟨n,hn⟩ := bounded_interior_trial_gain hU hπ
  obtain ⟨η,hη,hηn,hP⟩ := physical U n hU hΛU
  obtain ⟨h1,h2,h3,h4⟩ := cut_integrals hU n
  have hEvt := actual_tangent_trial_strict_gain hU (cut U n) (cut_meas U n) hn (cut_nonnegative_ae hU n)
    h1 h2 h3 h4 Λ η hη hηn hom full hP
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEvt
  refine ⟨δ^2,sq_pos_of_pos hδ,?_⟩
  intro g τ hg hgδ hτ hτδ
  have hsg := Real.sqrt_pos.mpr hg
  have hsδ : Real.sqrt g<δ := (sq_lt_sq₀ hsg.le hδ.le).mp (by rwa [Real.sq_sqrt hg.le])
  have hfinal := hsub (show Real.sqrt g∈Ioo 0 δ from ⟨hsg,hsδ⟩) τ hτ hτδ
  rwa [Real.sq_sqrt hg.le] at hfinal
end OverhauserActual

namespace OverhauserActual
lemma threshold_normalization : Real.pi * Real.sqrt Real.pi = Real.pi^(3/2:ℝ) := by
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one,Real.sqrt_eq_rpow]
end OverhauserActual
