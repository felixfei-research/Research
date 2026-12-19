import CaflischScalarModel
open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace CaflischScalar
variable {Ω Ψ Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ψ} {palm : Measure Ξ} {d : ℕ}

noncomputable def ScalarConductorInputs.mainGain (H : ScalarConductorInputs μ ν palm d) :=
  let a := activityProb H.coreRate H.guardRate
  let r := a*markProb H.coreRate
  a/2*(H.gCoef*(r/2)*(cellScale d H.Lcell H.delta/2)^d)

noncomputable def ScalarConductorInputs.shellGain (H : ScalarConductorInputs μ ν palm d) :=
  (((1-H.theta)⁻¹*H.mainGain/(2*markProb H.coreRate))^2)/(8/H.Lcell+3)^d

noncomputable def ScalarConductorInputs.shellEnergy
    (H : ScalarConductorInputs μ ν palm d) (T : ℝ) (j : Lattice d) :=
   squareInfluence μ ν (H.rows T).A₀ (H.rows T).A (H.rows T).L (H.rows T).Y j

lemma scalar_main_gain_pos (H : ScalarConductorInputs μ ν palm d) (hd : 0<d) : 0<H.mainGain := by
  obtain ⟨hp,_,ha,_⟩ := poisson_core_exact_activity H.corePos H.guardNonneg
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hL := H.Lpos
  have hδ := H.deltaPos
  have hg:=H.gPos
  unfold ScalarConductorInputs.mainGain cellScale
  positivity

lemma scalar_shell_gain_pos (H : ScalarConductorInputs μ ν palm d) (hd : 0<d) : 0<H.shellGain := by
  obtain ⟨hp,_,_,_⟩ := poisson_core_exact_activity H.corePos H.guardNonneg
  have hθ : 0<1-H.theta := sub_pos.mpr H.thetaLtOne
  have hG := scalar_main_gain_pos H hd
  have hL := H.Lpos
  unfold ScalarConductorInputs.shellGain
  positivity

set_option maxHeartbeats 900000 in
theorem scalar_shell_uniform_eventual [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : ScalarConductorInputs μ ν palm d) (hd : d=3 ∨ d=4) :
    ∃ R₀>0, ∀ᶠ T : ℝ in atTop, ∀ R≥R₀, R≤H.kappa*Real.sqrt T →
      H.shellGain*R^(4-d) ≤
        ∑ j∈physicalShell d (shellCeiling H.Lcell R) H.Lcell R, H.shellEnergy T j := by
  obtain ⟨hp,hp1,ha,_⟩ := poisson_core_exact_activity H.corePos H.guardNonneg
  have hd₀ : 0<d := by rcases hd with h|h <;> omega
  have hd₂ : 2≤d := by rcases hd with h|h <;> omega
  let a := activityProb H.coreRate H.guardRate
  let p := markProb H.coreRate
  let r := a*p
  let b := (1-H.theta)⁻¹
  let Ccard := (8/H.Lcell+3)^d
  let E := Ccard*(p/(1-p))*H.errCoef
  have hp' : 0<p := hp
  have hp1' : p<1 := hp1
  have hr : 0<r := mul_pos ha hp
  have hb : 0<b := inv_pos.mpr (sub_pos.mpr H.thetaLtOne)
  have hL := H.Lpos
  have hδ := H.deltaPos
  have hCard : 0<Ccard := by dsimp [Ccard]; positivity
  have hE : 0≤E := mul_nonneg (mul_nonneg hCard.le (div_nonneg hp'.le (sub_nonneg.mpr hp1'.le))) H.errNonneg
  have hG := scalar_main_gain_pos H hd₀
  have hA : 0<b*H.mainGain/4 := by positivity
  have hsc : 0<cellScale d H.Lcell H.delta := by
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd₀
    unfold cellScale
    positivity
  have hCount := shell_count_error_eventual hd₀ hL hδ ha (show 0<r/8 by positivity)
  have hRAll : ∀ᶠ R : ℝ in atTop, 8≤R ∧ H.firstR≤R ∧ 2≤H.delta*R ∧
      2≤cellScale d H.Lcell H.delta*R ∧ E*H.gradientMoment≤(b*H.mainGain/4)*R ∧
      (((2*meshCeiling d H.Lcell H.delta+1)^d:ℕ):ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(r/8)*((cellWidth d H.Lcell H.delta R:ℝ)^d))) ≤ ENNReal.ofReal (a/2) := by
    filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop H.firstR,
      eventually_ge_atTop (2/H.delta),eventually_ge_atTop (2/(cellScale d H.Lcell H.delta)),
      eventually_ge_atTop ((E*H.gradientMoment)/(b*H.mainGain/4)),hCount] with R h8 hFirst hDR hSR hER hCountR
    exact ⟨h8,hFirst,by nlinarith [(div_le_iff₀ hδ).mp hDR],
      by nlinarith [(div_le_iff₀ hsc).mp hSR],by nlinarith [(div_le_iff₀ hA).mp hER],hCountR⟩
  obtain ⟨Ro,hRo⟩ := eventually_atTop.mp hRAll
  let R₀ := max 8 Ro
  refine ⟨R₀,by dsimp [R₀]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  have hδM : 0<(b*H.mainGain/4)/(E+1) := div_pos hA (by linarith)
  filter_upwards [eventually_ge_atTop H.firstT,eventually_ge_atTop (H.kappa^2),
    H.meanMomentVanish.eventually_lt_const hδM] with T hT hTκ hErr
  intro R hR₀ hRT
  have hκsqrt : H.kappa≤Real.sqrt T := (Real.le_sqrt H.kappaPos.le ((sq_nonneg _).trans hTκ)).mpr hTκ
  have hT0 : 0≤T := (sq_nonneg _).trans hTκ
  have hRleT : R≤T := hRT.trans ((mul_le_mul_of_nonneg_right hκsqrt (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hT0))
  rcases hRo R ((le_max_right (8:ℝ) Ro).trans hR₀) with ⟨h8,hFirst,hDR,hSR,hGrad,hCountR⟩
  have hR : 0<R := by linarith
  have hEr : E*H.meanMoment T≤b*H.mainGain/4 := by
    have h := (lt_div_iff₀ (show 0<E+1 by linarith)).mp hErr
    nlinarith only [h,H.meanMomentNonneg T]
  let J := physicalShell d (shellCeiling H.Lcell R) H.Lcell R
  have hCardR := (shell_mesh_quantities hd₀ hL hδ h8 hDR hSR).2.2.2.2.2
  have hGreen := physical_coarse_green_lower hd₂ (H.rows T) (H.obsMeas T) ha
    (le_of_eq (H.activityLaw T).symm) (H.independentAcceptedChernoff T)
    hr (by positivity : 0<r/8) hL hδ H.deltaSmall h8 hDR hSR hCountR
    (H.obs T) (H.ghost T) (H.green T) H.gPos (H.obsCore T) (H.ghostCore T)
    (H.greenNonneg T) (H.plateau T hT R hFirst hRT) (H.greenInt T J)
  exact scalar_physical_shell_energy hd hp hp1 (H.rows T) J (H.green T) (H.ghost T)
    (H.gradientLocal T) (H.meanLocal T) (H.localGradientInt T) (H.localMeanInt T)
    hR hCard hCardR hb hG H.errNonneg H.gradientNonneg (H.meanMomentNonneg T)
    hGrad hEr (fun j _=> H.localGradientBound T hT j) (fun j _=>H.localMeanBound T hT j)
    (H.greenInt T J) hGreen (H.insertError T hT R hFirst hRT hRleT)

set_option maxHeartbeats 900000 in
theorem actual_scalar_conductor_palm_rates [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure palm] (H : ScalarConductorInputs μ ν palm d) (hd : d=3 ∨ d=4) :
    ∃ c>0, ∃ C>0, ∀ᶠ T : ℝ in atTop,
      c*scalarVarianceScale d T≤variance (H.U T) palm ∧
        variance (H.U T) palm≤C*scalarVarianceScale d T := by
  obtain ⟨R₀,hR₀,hShell⟩ := scalar_shell_uniform_eventual H hd
  obtain ⟨C,hC,hUpper⟩ := H.momentUpper
  have hd₀ : 0<d := by rcases hd with h|h <;> omega
  obtain ⟨hp,hp1,_,_⟩ := poisson_core_exact_activity H.corePos H.guardNonneg
  let p := markProb H.coreRate
  have hp' : 0<p := hp
  have hp1' : p<1 := hp1
  let g := H.shellGain
  let u := H.theta*H.Lcell^d
  let c₀ := (p^2*(1-p))*g/u
  have hg : 0<g := scalar_shell_gain_pos H hd₀
  have hu : 0<u := mul_pos H.thetaPos (pow_pos H.Lpos _)
  have hpNeg : 0<1-p := sub_pos.mpr hp1'
  have hc₀ : 0<c₀ := by unfold c₀; positivity
  have hκ := H.kappaPos
  have hLog : 0<Real.log 32 := Real.log_pos (by norm_num)
  have hPalm T (J : Finset (Lattice d)) :
      p^2*(1-p)*(∑ j∈J,H.shellEnergy T j) ≤ u*variance (H.U T) palm :=
    scalar_masked_palm_bessel μ ν palm (H.U T) p H.theta (H.Lcell^d) hp hp1
      (H.rows T).A₀ (H.rows T).A (H.rows T).L (H.rows T).Y J (H.rows T).hRow (H.rows T).hCoin
      (H.rows T).rowInt (H.rows T).rowSqInt (H.rows T).maskedSqInt (H.campbell T)
  have hRmax : ∀ᶠ T : ℝ in atTop, R₀≤H.kappa*Real.sqrt T := by
    filter_upwards [eventually_ge_atTop ((R₀/H.kappa)^2)] with T hT
    have hh := (Real.le_sqrt (div_nonneg hR₀.le hκ.le) ((sq_nonneg _).trans hT)).mpr hT
    exact (div_le_iff₀ hκ).mp hh |>.trans_eq (by ring)
  rcases hd with hd3|hd4
  · refine ⟨c₀*H.kappa,mul_pos hc₀ hκ,C,hC,?_⟩
    filter_upwards [hShell,hUpper,hRmax] with T hShell hUpper hRmax
    let R := H.kappa*Real.sqrt T
    let J := physicalShell d (shellCeiling H.Lcell R) H.Lcell R
    have h := hShell R hRmax le_rfl
    have hpow : 4-d=1 := by omega
    rw [hpow,pow_one] at h
    have hm := (mul_le_mul_of_nonneg_left h (show 0≤p^2*(1-p) by positivity)).trans (hPalm T J)
    have ho : (p^2*(1-p)*(g*R))/u≤variance (H.U T) palm := (div_le_iff₀ hu).mpr
      (by simpa only [g,mul_comm u] using hm)
    have hU := (variance_le_expectation_sq (H.palmCenteredValues T)).trans hUpper
    rw [scalarVarianceScale, if_pos hd3] at *
    refine ⟨?_,hU⟩
    convert ho using 1
    dsimp [c₀,R]
    ring
  · refine ⟨c₀/(4*Real.log 32),by positivity,C,hC,?_⟩
    filter_upwards [hShell,hUpper,eventually_gt_atTop (0:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (4*|Real.log (H.kappa/R₀)|)] with T hShell hUpper hT hBig
    obtain ⟨N,hN,hR⟩ := available_logarithmic_shells hR₀ hκ hT hBig
    let J n := physicalShell d (shellCeiling H.Lcell (shellRadius R₀ n)) H.Lcell (shellRadius R₀ n)
    have hDis n k (hne : n≠k) : Disjoint (J n) (J k) := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact physical_shells_disjoint (radii_separate hR₀ h)
      · exact (physical_shells_disjoint (radii_separate hR₀ h)).symm
    have hn n (hn : n∈Finset.range N) : g≤∑ j∈J n,H.shellEnergy T j := by
      have h := hShell (shellRadius R₀ n) (first_shell_le hR₀ n) (hR n hn)
      have hpow : 4-d=0 := by omega
      simpa only [hpow,pow_zero,mul_one] using h
    have hPos j : 0≤H.shellEnergy T j := by
      apply integral_nonneg
      intro ω
      exact mul_nonneg (bothWeight_nonneg (H.rows T).A₀ (H.rows T).A ω j) (sq_nonneg _)
    have hSum := union_disjoint_shell_energy J (H.shellEnergy T) hPos hDis N hn
    have hSum' := (mul_le_mul_of_nonneg_right hN hg.le).trans hSum
    have hm := (mul_le_mul_of_nonneg_left hSum' (show 0≤p^2*(1-p) by positivity)).trans (hPalm T _)
    have ho : (p^2*(1-p)*(Real.log T/(4*Real.log 32)*g))/u≤variance (H.U T) palm :=
      (div_le_iff₀ hu).mpr (by simpa only [mul_comm u] using hm)
    have hU := (variance_le_expectation_sq (H.palmCenteredValues T)).trans hUpper
    have hne : d≠3 := by omega
    rw [scalarVarianceScale, if_neg hne] at *
    refine ⟨?_,hU⟩
    convert ho using 1
    dsimp [c₀]
    ring

end CaflischScalar
