import BBMWallInputs
import BBMBarrierRecovery
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BBMConvergent
noncomputable def radialA (D : ℕ) : ℝ := (D-2:ℝ)/2
noncomputable def criticalP (D : ℕ) : ℝ := 1+1/(2*radialA D)
noncomputable def rootN (n : ℕ) : ℝ := Real.sqrt (1+n)
noncomputable def decayingN (n : ℕ) : ℝ := (rootN n)⁻¹

theorem rootN_pos (n : ℕ) : 0<rootN n := Real.sqrt_pos.2 (by positivity)

theorem decayingN_limit : Tendsto decayingN atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1+(n:ℝ))) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hR : Tendsto rootN atTop atTop := by
    change Tendsto (fun n : ℕ => Real.sqrt (1+(n:ℝ))) atTop atTop
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp h
  exact hR.inv_tendsto_atTop

/-- Named external BBM inputs: projected many-to-one/Campbell,
killed-Brownian Markov/reflection and harmonic bounds, GMR no-crossing exhaustion,
and projected martingale convergence/tightness. No angular integrability is assumed. -/
structure ActualProjectedBBM {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (L : ℝ→ℝ) (D : ℕ) (Zlim : Ω×Θ→ℝ) where
  wall : ℕ→ℝ→ℝ
  A : ℕ→ℝ
  M : ℕ→Ω×Θ→ℝ
  earlyBound : ℕ→ℝ
  increment : ℕ→ℝ
  harmBound : ℕ→ℝ
  inputs : ∀ k,UniformBarrierBBM μ (wall k) (M k) (earlyBound k) (increment k) (harmBound k)
  earlyNonneg : ∀ k,0≤earlyBound k
  incrementNonneg : ∀ k,0 ≤ increment k
  harmGeOne : ∀ k,1≤harmBound k
  E : ℕ→Set Ω
  eventMeas : ∀ k,MeasurableSet (E k)
  noCrossingExhaustion :
    (∃ Y : ℝ, (∫⁻ s in Ioi (Real.exp Y),
      ENNReal.ofReal (s⁻¹*(L (Real.log s))^(-1/criticalP D)))≠⊤) →
    ∀ᵐ ω ∂μ, ∃ k, ω∈E k
  wallCont : ∀ k,Continuous (wall k)
  wallNonneg : ∀ k s,0≤s → 0≤wall k s
  largeWall : ∀ k,∀ᶠ s in atTop,wall k s=criticalWall L (criticalP D) (radialA D) (A k) s
  wallRatio : ∀ k,Tendsto (fun s : ℝ=>wall k s/Real.log s) atTop (𝓝 (radialA D))
  wallOverRoot : ∀ k,Tendsto (fun n : ℕ => wall k n/rootN n) atTop (𝓝 0)
  W : ℕ→Ω×Θ→ℝ
  Z : ℕ→Ω×Θ→ℝ
  ZMeas : ∀ n, Measurable (Z n)
  ZlimMeas : Measurable Zlim
  Zconv : ∀ θ,∀ᵐ ω ∂μ,Tendsto (fun n=>Z n (ω,θ)) atTop (𝓝 (Zlim (ω,θ)))
  Wtight : ∀ θ ε, 0<ε → ∃ R > (0:ℝ),∀ n, μ {ω | R≤ |rootN n*W n (ω,θ)|}≤ε
  Wnonneg : ∀ θ n ω,0≤W n (ω,θ)
  compareOnNoCrossing : ∀ k θ n, ∀ᵐ ω ∂μ.restrict (E k),
    0≤((inputs k).tree θ n ω).mass - Z n (ω,θ) ∧
    ((inputs k).tree θ n ω).mass - Z n (ω,θ) ≤ wall k n*W n (ω,θ)+
      harmBound k*decayingN n*((1+wall k n)*W n (ω,θ)+Z n (ω,θ))

theorem actual_recover_at_no_crossing {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {L : ℝ→ℝ} {D : ℕ} {Zlim : Ω×Θ→ℝ}
    (B : ActualProjectedBBM μ L D Zlim) (k : ℕ) (θ : Θ) :
    (fun ω=>B.M k (ω,θ)) =ᵐ[μ.restrict (B.E k)] (fun ω=>Zlim (ω,θ)) := by
  let a := fun n : ℕ => B.wall k n/rootN n +
    B.harmBound k*(decayingN n+B.wall k n/rootN n)*decayingN n
  let b := fun n : ℕ => B.harmBound k*decayingN n
  have ha' : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (B.wallOverRoot k).add
      (((decayingN_limit.add (B.wallOverRoot k)).const_mul (B.harmBound k)).mul decayingN_limit)
  have hb' : Tendsto b atTop (𝓝 0) := by simp [b]; simpa using decayingN_limit.const_mul (B.harmBound k)
  have hM' : ∀ᵐ ω ∂μ.restrict (B.E k),Tendsto (fun n=>((B.inputs k).tree θ n ω).mass)
      atTop (𝓝 (B.M k (ω,θ))) :=
    ae_mono (Measure.restrict_le_self) ((B.inputs k).rootLimit θ)
  have hZ' := ae_mono (Measure.restrict_le_self (s:=B.E k)) (B.Zconv θ)
  refine actual_no_crossing_direction μ (c:=rootN) (W:=fun n ω=>B.W n (ω,θ)) ((B.inputs k).massMeas θ)
    (fun n=>(B.ZMeas n).comp (measurable_id.prodMk measurable_const)) hM' hZ' ha' hb' ?_ ?_
  · intro ε hε
    obtain ⟨R,hR,hT⟩ := B.Wtight θ ε hε
    exact ⟨R,hR,fun n => (Measure.restrict_le_self (s:=B.E k) _).trans (hT n)⟩
  · intro n
    filter_upwards [B.compareOnNoCrossing k θ n] with ω hw
    refine ⟨hw.1,hw.2.trans_eq ?_⟩
    have hr : 0<rootN n := rootN_pos _
    rw [abs_of_nonneg (mul_nonneg hr.le (B.Wnonneg θ n ω))]
    dsimp [a,b,decayingN]
    field_simp
    ring

theorem actual_bbm_critical_convergent {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (σ : Measure Θ) [IsFiniteMeasure σ]
    {L : ℝ→ℝ} {D : ℕ} {Zlim : Ω×Θ→ℝ} {X b P Y₀ : ℝ}
    (hD : 3≤D) (B : ActualProjectedBBM μ L D Zlim) (H : PotterControl L X b P)
    (hL : Continuous L) (hLp : ∀ y,0<L y)
    (hmono : ∀ u≥X, ∀ v≥u, L u≤L v)
    (hTest : (∫⁻ y in Ioi Y₀,logCriterion L (criticalP D) y)≠⊤) :
    ∀ᵐ ω ∂μ,(∫⁻ θ,criticalCost L (criticalP D) (Zlim (ω,θ)) ∂σ)≠⊤ := by
  let a := radialA D
  let p := criticalP D
  have hDc : (3:ℝ)≤D := by exact_mod_cast hD
  have ha₂ : (1/2:ℝ)≤a := by unfold a radialA; linarith
  have ha : 0<a := (by norm_num : (0:ℝ)<1/2).trans_le ha₂
  have hp : 1<p := by unfold p criticalP; exact lt_add_of_pos_right _ (div_pos zero_lt_one (by positivity))
  have hp₂ : p≤2 := by
    change 1+1/(2*a)≤2
    have h1 : 1/(2*a)≤1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  have haq : a*(p-1)=1/2 := by
    change a*(1+1/(2*a)-1)=1/2
    field_simp
    ring
  let d := min ((p-1)/2) (1/X)
  let q := (p-1)/2
  have hq : 0<q := by dsimp [q]; linarith
  have hd : 0<d := lt_min hq (div_pos zero_lt_one H.threshold)
  have hdX : d*X≤1 := by
    have hh : d≤1/X := min_le_right _ _
    exact (le_div_iff₀ H.threshold).1 hh
  have hqd : q≤p-1-d := by
    have hh : d≤q := min_le_left _ _
    dsimp [q] at hh ⊢
    linarith
  have hRadial : (∫⁻ s in Ioi (Real.exp Y₀), ENNReal.ofReal (s⁻¹*(L (Real.log s))^(-1/p)))≠⊤ := by
    rw [actual_log_time_substitution]
    exact hTest
  apply actual_countable_no_crossing_angular μ σ B.eventMeas (B.noCrossingExhaustion ⟨Y₀,hRadial⟩)
    (fun k=>(B.inputs k).rootLimitMeas) B.ZlimMeas (actual_recover_at_no_crossing μ B)
  intro k
  obtain ⟨Y,G₀,D₁,D₂,hY,hY₀,hG₀,hD₁,hD₂,hLoc,hLarge⟩ :=
    actual_chosen_wall_threshold ha hd (B.largeWall k) (B.wallRatio k) (B.wallCont k) (B.wallNonneg k)
  obtain ⟨U,hU⟩ := actual_wall_terminal_bounded H hp haq (B.wallCont k) (B.largeWall k)
  have hTest' : (∫⁻ y in Ioi Y,logCriterion L p y)≠⊤ :=
    ne_top_of_le_ne_top hTest (lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi hY₀) le_rfl) le_rfl)
  have hE : 1≤Real.exp Y := Real.one_le_exp hY
  exact actual_single_barrier_critical_angular μ σ (B.inputs k) H hp hp₂ haq hd hdX hq hqd
    (B.earlyNonneg k) (B.incrementNonneg k) (B.harmGeOne k) hG₀ hY hD₁ hD₂
    (fun s hs => ⟨B.wallNonneg k _ (zero_le_one.trans hs.1.le),hLoc _ ⟨zero_le_one.trans hs.1.le,hs.2⟩⟩)
    hLarge hTest' hL hLp hmono (B.wallCont k).measurable (B.wallNonneg k)
    (fun s hs=>hLoc _ ⟨hs.1,hs.2.trans hE⟩) hU

end BBMConvergent
