import XuStoppedLimit
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace XuSchwarz
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

noncomputable def productCrossDrift (h : ℝ×ℝ→ℝ) (H : ℝ→ℝ) (x v : Walkers N) : ℝ :=
  thirdProduct h x v * crossGenerator (fun p=>(actualPairSlopeTwo H (x p.2-x p.1) (v p.2-v p.1))⁻¹)

theorem actual_product_cross_drift_pos {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ}
    (hs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) H) (hH : ∀ u,0<H u) (hm : Monotone H)
    (ode : scalarODE H) (profile : TricomiProfile H)
    (hplus : ∀ a u,0<a→0<h (a,u)) (hN : 3≤N)
    (x v : Walkers N) (hx : StrictMono x) : 0<productCrossDrift h H x v := by
  unfold productCrossDrift
  rw [cross_generator_is_signed x v (fun a u=>(actualPairSlopeTwo H a u)⁻¹)]
  exact mul_pos (lamperti_product_positive h x v hx hplus)
    (actual_xu_schwarz_strict_triple_drift hs hH hm ode profile hN x v hx)

noncomputable def martingaleDrift (h : ℝ×ℝ→ℝ) (H : ℝ→ℝ)
    (x v : Walkers N) (B : ℝ→Walkers N) (t : ℝ) : ℝ :=
  Real.exp (pairCountExponent N*t)*productCrossDrift h H (lampertiX x v B t) (lampertiV v B t)

noncomputable def accumulateDrift (h : ℝ×ℝ→ℝ) (H : ℝ→ℝ) (x v : Walkers N)
    (B : ℝ→Walkers N) (T : ℝ) : ℝ :=
  ∫ t in 0..T,martingaleDrift h H x v B t

theorem positive_localized_drift {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ}
    (hs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) H) (hH : ∀ u,0<H u) (hm : Monotone H)
    (ode : scalarODE H) (profile : TricomiProfile H)
    (hplus : ∀ a u,0<a→0<h (a,u)) (hN : 3≤N)
    (x v : Walkers N) (B : ℝ→Walkers N) {T : ℝ} (hT : 0<T)
    (hOrder : ∀ t∈Icc 0 T,StrictMono (lampertiX x v B t))
    (hDriftInt : IntervalIntegrable (martingaleDrift h H x v B) volume 0 T) :
    0<accumulateDrift h H x v B T := by
  have hPos (t : ℝ) (ht : t∈Ioc 0 T) : 0<martingaleDrift h H x v B t :=
    mul_pos (Real.exp_pos _) (actual_product_cross_drift_pos hs hH hm ode profile hplus hN
      _ _ (hOrder t ⟨ht.1.le,ht.2⟩))
  unfold accumulateDrift
  rw [intervalIntegral.integral_of_le hT.le]
  apply (integral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioc).2
    (.of_forall fun t ht=>(hPos t ht).le)) hDriftInt.1).2
  have hsubset : Ioc 0 T ⊆ Function.support (martingaleDrift h H x v B) :=
    fun t ht=>(hPos t ht).ne'
  exact (show 0<(volume.restrict (Ioc 0 T)) (Ioc 0 T) by rw [Measure.restrict_apply measurableSet_Ioc,inter_self,Real.volume_Ioc,sub_zero]; exact ENNReal.ofReal_pos.mpr hT)
    |>.trans_le (measure_mono hsubset)

theorem localized_drift_order {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ}
    (hs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) H) (hH : ∀ u,0<H u) (hm : Monotone H)
    (ode : scalarODE H) (profile : TricomiProfile H)
    (hplus : ∀ a u,0<a→0<h (a,u)) (hN : 3≤N)
    (x v : Walkers N) (B : ℝ→Walkers N) {T U : ℝ} (hT : 0≤T) (htu : T≤U)
    (hOrder : ∀ t∈Icc 0 U,StrictMono (lampertiX x v B t))
    (hDriftInt : IntervalIntegrable (martingaleDrift h H x v B) volume 0 U) :
    accumulateDrift h H x v B T ≤ accumulateDrift h H x v B U := by
  unfold accumulateDrift
  refine intervalIntegral.integral_mono_interval le_rfl hT htu ?_ hDriftInt
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht=>
    (mul_pos (Real.exp_pos _) (actual_product_cross_drift_pos hs hH hm ode profile hplus hN
      _ _ (hOrder t ⟨ht.1.le,ht.2⟩))).le)

structure StoppedOU (μ : Measure Ω) (h : ℝ×ℝ→ℝ) (H : ℝ→ℝ)
    (x v : Walkers N) (B : Ω→ℝ→Walkers N) (s : ℝ)
    (T : Ω→ℝ) (Tn : ℕ→Ω→ℝ) (cap : Ω→ℝ)
    (D : Ω→ℝ→ℝ) : Prop where
  path : ∀ᵐ ω ∂μ, (∀ i,Continuous (fun t=>B ω t i)) ∧ 0<T ω ∧
    (survivesTo x v (B ω) s→T ω=s) ∧
    (∀ t∈Ioo 0 (T ω),StrictMono (lampertiX x v (B ω) t)) ∧
    (¬survivesTo x v (B ω) s→∃ i j : Fin N,i<j ∧
      lampertiX x v (B ω) (T ω) j=lampertiX x v (B ω) (T ω) i) ∧
    Monotone (lampertiX x v (B ω) (T ω)) ∧
    Tendsto (fun n=>Tn n ω) atTop (𝓝 (T ω)) ∧
    (∀ n,0≤Tn n ω ∧ Tn n ω≤s ∧ StrictMono (lampertiX x v (B ω) (Tn n ω)))
  terminalMeasurable : ∀ n,AEStronglyMeasurable (fun ω=>Real.exp (pairCountExponent N*Tn n ω)*
    thirdProduct h (lampertiX x v (B ω) (Tn n ω)) (lampertiV v (B ω) (Tn n ω))) μ
  capBound : ∀ᵐ ω ∂μ,0≤cap ω ∧ ∀ t∈Icc 0 s,∀ i,
    |lampertiX x v (B ω) t i|≤cap ω ∧ |lampertiV v (B ω) t i|≤cap ω
  capMoments : ∀ k : ℕ,Integrable (fun ω=>(1+4*cap ω)^k) μ
  positiveFirstStop : ∀ᵐ ω ∂μ,0<Tn 0 ω
  monotoneStops : ∀ᵐ ω ∂μ,Monotone (fun n=>Tn n ω)
  localizedInterior : ∀ᵐ ω ∂μ,∀ n,∀ t∈Icc 0 (Tn n ω),StrictMono (lampertiX x v (B ω) t)
  localizedDriftTimeIntegrable : ∀ᵐ ω ∂μ,∀ n,
    IntervalIntegrable (D ω) volume 0 (Tn n ω)
  localizedDriftIntegrable : ∀ n,Integrable (fun ω=>∫ t in 0..(Tn n ω),D ω t) μ
  stoppedIto : ∀ n,
    (∫ ω,Real.exp (pairCountExponent N*Tn n ω)*
      thirdProduct h (lampertiX x v (B ω) (Tn n ω)) (lampertiV v (B ω) (Tn n ω)) ∂μ) =
      thirdProduct h x v+∫ ω,(∫ t in 0..(Tn n ω),D ω t) ∂μ

theorem actual_killed_semigroup_strict
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : ℝ×ℝ→ℝ} {H : ℝ→ℝ}
    (hs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) H) (hH : ∀ u,0<H u) (hm : Monotone H)
    (ode : scalarODE H) (profile : TricomiProfile H)
    (hplus : ∀ a u,0<a→0<h (a,u)) (hN : 3≤N)
    (hCont : ContinuousOn h {p | 0≤p.1}) (hzero : ∀ u≤0,h (0,u)=0)
    (hGrowth : ∃ C≥0,∃ k : ℕ,∀ a u,0≤a→|h (a,u)|≤C*(1+|a|+|u|)^k)
    (x v : Walkers N) (B : Ω→ℝ→Walkers N) {s : ℝ} (hs0 : 0<s)
    (T : Ω→ℝ) (Tn : ℕ→Ω→ℝ) (cap : Ω→ℝ)
    (hOU : StoppedOU μ h H x v B s T Tn cap (fun ω=>martingaleDrift h H x v (B ω))) :
    Real.exp (-pairCountExponent N*s)*thirdProduct h x v <
      ∫ ω,killedTerminal h x v (B ω) s ∂μ := by
  let A := fun n=>∫ ω,accumulateDrift h H x v (B ω) (Tn n ω) ∂μ
  have hA0ae : ∀ᵐ ω ∂μ,0<accumulateDrift h H x v (B ω) (Tn 0 ω) := by
    filter_upwards [hOU.positiveFirstStop,hOU.localizedInterior,hOU.localizedDriftTimeIntegrable] with ω h0 hI hD
    exact positive_localized_drift hs hH hm ode profile hplus hN x v (B ω) h0 (hI 0) (hD 0)
  have hA0 : 0<A 0 := by
    unfold A
    apply (integral_pos_iff_support_of_nonneg_ae (hA0ae.mono fun ω hω=>hω.le)
      (hOU.localizedDriftIntegrable 0)).2
    have hFull : ∀ᵐ ω ∂μ,ω∈Function.support (fun ω=>accumulateDrift h H x v (B ω) (Tn 0 ω)) :=
      hA0ae.mono fun ω hω=>hω.ne'
    have he : μ (Function.support (fun ω=>accumulateDrift h H x v (B ω) (Tn 0 ω)))=μ Set.univ :=
      measure_congr (ae_eq_univ.2 hFull)
    rw [he,measure_univ]
    norm_num
  have hAn (n : ℕ) : A 0≤A n := by
    unfold A
    apply integral_mono_ae (hOU.localizedDriftIntegrable 0) (hOU.localizedDriftIntegrable n)
    filter_upwards [hOU.positiveFirstStop,hOU.monotoneStops,hOU.localizedInterior,hOU.localizedDriftTimeIntegrable] with ω h0 hM hI hD
    exact localized_drift_order hs hH hm ode profile hplus hN x v (B ω) h0.le
      (hM (Nat.zero_le n)) (hI n) (hD n)
  have hLimit := actual_stopped_expectation_converges μ h x v B hs0 T Tn hCont hzero hGrowth
    hOU.path hOU.terminalMeasurable cap hOU.capBound hOU.capMoments
  have HH := le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit (fun n=>by
    rw [hOU.stoppedIto n]; exact add_le_add_left (hAn n) _)
  have hS : thirdProduct h x v < Real.exp (pairCountExponent N*s) *
      (∫ ω,killedTerminal h x v (B ω) s ∂μ) := by linarith
  have he : thirdProduct h x v / Real.exp (pairCountExponent N*s) <
       ∫ ω,killedTerminal h x v (B ω) s ∂μ :=
    (div_lt_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using hS)
  simpa [div_eq_mul_inv,Real.exp_neg,neg_mul,mul_comm] using he

end XuSchwarz
