import BBMOrliczLimit
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BBMConvergent

theorem compact_critical_cost_bound {L : ℝ→ℝ} {p R : ℝ}
    (hL : Continuous L) (hLp : ∀ x,0<L x) (hp : 0≤p) :
    ∃ B : ℝ≥0∞, B≠⊤ ∧ ∀ x∈Icc 0 R,criticalCost L p x≤B := by
  let f := fun x : ℝ => x^p/L (Real.log (Real.exp 1+x))
  have hc : ContinuousOn f (Icc (0:ℝ) R) := by
    intro x hx
    have hxx : 0≤x := hx.1
    have hD : ContinuousAt (fun y : ℝ => L (Real.log (Real.exp 1+y))) x :=
      hL.continuousAt.comp ((Real.continuousAt_log (x:=Real.exp 1+x) (by linarith [Real.exp_pos 1])).comp
        (continuousAt_const.add continuousAt_id))
    exact ((Real.continuousAt_rpow_const x p (Or.inr hp)).div hD (hLp (Real.log (Real.exp 1+x))).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,fun x hx=> ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem f hx))⟩

structure UniformBarrierBBM {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (g : ℝ→ℝ) (M : Ω×Θ→ℝ) (G K C : ℝ) where
  tree : Θ→ℕ→Ω→KilledTree
  harmonic : ℝ→ℝ→ℝ
  spine : Θ→ℝ→Measure ℝ
  horizon : ∀ θ n, FiniteSpineHorizon μ (tree θ n) (n:ℝ) g harmonic (spine θ)
  massMeas : ∀ θ n, Measurable (fun ω => (tree θ n ω).mass)
  rootLimitNonneg : ∀ w,0≤M w
  rootLimitMeas : Measurable M
  rootLimit : ∀ θ, ∀ᵐ ω ∂μ, Tendsto (fun n => (tree θ n ω).mass) atTop (𝓝 (M (ω,θ)))
  Hpos : ∀ s z,0≤z → 0≤harmonic s z ∧ harmonic s z≤C*(1+z)
  endpointSubprob : ∀ θ s,(spine θ s) univ≤1
  endpointGap : ∀ θ s,∀ᵐ z ∂spine θ s,0≤z
  threeBlocks : ∀ θ s,1<s → ThreeBlockData g (spine θ s) s G K
  incrementPos : ∀ s>1, g (s/6)≤g (s/3)
  incrementBound : ∀ s>1, g (s/3)-g (s/6)≤K

theorem actual_single_barrier_critical_angular {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (σ : Measure Θ) [IsFiniteMeasure σ]
    {L g : ℝ→ℝ} {M : Ω×Θ→ℝ} {X b P d p a A Y D₁ D₂ G₀ G K C q₀ U : ℝ}
    (W : UniformBarrierBBM μ g M G K C)
    (H : PotterControl L X b P) (hp : 1<p) (hp₂ : p≤2) (ha : a*(p-1)=1/2)
    (hd : 0<d) (hdX : d*X≤1) (hq₀ : 0<q₀) (hq : q₀≤p-1-d)
    (hG : 0≤G) (hK : 0≤K) (hC : 1≤C) (hG₀ : 0≤G₀)
    (hY : 0≤Y) (hD₁ : 1≤D₁) (hD₂ : 1≤D₂)
    (hLoc : ∀ s∈Ioc 1 (Real.exp Y),0≤g s ∧ g s≤G₀)
    (hLarge : ∀ s>Real.exp Y,
      g s=criticalWall L p a A s ∧
      2≤d*g s ∧ X≤Real.log s ∧ X≤Real.log (Real.exp 1+s) ∧ X≤g s ∧
      Real.log (Real.exp 1+s)≤D₁*Real.log s ∧ Real.log s≤D₂*g s)
    (hTest : (∫⁻ y in Ioi Y,logCriterion L p y)≠⊤)
    (hL : Continuous L) (hLp : ∀ x,0<L x)
    (hmono : ∀ u≥X, ∀ v≥u, L u≤L v) (hg : Measurable g)
    (hg0 : ∀ s≥0,0≤g s) (hshort : ∀ s∈Icc 0 1,g s≤G₀)
    (hU : ∀ n : ℕ, 1<n → (n:ℝ)^(-(3/2:ℝ))*Real.exp ((p-1)*g n) ≤ U) :
    ∀ᵐ ω ∂μ, (∫⁻ θ,criticalCost L p (M (ω,θ)) ∂σ)≠⊤ := by
  let B₁ := ENNReal.ofReal (Real.exp G₀*(2+4/q₀^2))
  let B₂ := ENNReal.ofReal (heatBlockConstant G K)*zMoment q₀
  let B₀ := B₁+B₂*ENNReal.ofReal U
  let B := ENNReal.ofReal (C^2)*B₀+8*ENNReal.ofReal (C^2)*B₁
  let D := 8*ENNReal.ofReal (C^2)*B₂
  have hB₂ : B₂≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (zMoment_finite hq₀)
  have hB₀ : B₀≠⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top hB₂ ENNReal.ofReal_ne_top⟩
  have hSC : 0≤heatBlockConstant G K := by
    unfold heatBlockConstant heatCeil
    positivity
  have hM (δ : ℝ) (hδ : δ∈Ioc 0 d) (θ : Θ) :
      (∫⁻ ω,ENNReal.ofReal (M (ω,θ)^(p-δ)) ∂μ) ≤ B+D*(∫⁻ s in Ioi 1,exponentWeight g (p-1-δ) s) := by
    have hp₁' : 1≤p-δ := by linarith [hδ.2]
    have hp₂' : p-δ≤2 := by linarith [hδ.1]
    have hq' : q₀≤p-δ-1 := by linarith [hδ.2]
    have hs (s : ℝ) (hs₂ : s∈Icc 0 1) :
        endpointMoment (W.spine θ) g (p-δ) s≤B₁ :=
      weighted_short_endpoint hG₀ (hshort _ hs₂) hq₀ hq' (by linarith) hp₂'
        (W.endpointSubprob θ s) (W.endpointGap θ s)
    have hl (s : ℝ) (hs' : s∈Ioi (1:ℝ)) :
        endpointMoment (W.spine θ) g (p-δ) s≤B₂*exponentWeight g (p-δ-1) s := by
      have hz : 1<s := hs'
      exact weighted_long_uniform hSC (by linarith) hq' hp₂'
        (killed_endpoint_density_comparison (by linarith) hG hK (W.incrementPos s hz)
          (W.incrementBound s hz) (W.threeBlocks θ s hz))
    have ht (n : ℕ) : endpointMoment (W.spine θ) g (p-δ) (n:ℝ)≤B₀ := by
      by_cases hn : n≤1
      · exact (hs _ ⟨Nat.cast_nonneg _,by exact_mod_cast hn⟩).trans le_self_add
      · have hn' : 1<n := lt_of_not_ge hn
        have hn'' : 1<(n:ℝ) := by exact_mod_cast hn'
        have He : exponentWeight g (p-δ-1) (n:ℝ)≤ENNReal.ofReal U := by
          unfold exponentWeight
          apply ENNReal.ofReal_le_ofReal
          refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hU n hn')
          nlinarith only [mul_nonneg hδ.1.le (hg0 _ (Nat.cast_nonneg n))]
        exact (hl _ hn'').trans ((mul_le_mul_left' He B₂).trans le_add_self)
    have hh := actual_killed_moment_at_infinity (W.horizon θ) hp₁' hp₂' hC W.Hpos
      (W.massMeas θ) (W.rootLimit θ) (fun s hs' => hs _ ⟨hs'.1.le,hs'.2⟩) hl hB₂ ht
    convert hh using 1
    rw [show p-δ-1=p-1-δ by ring]
    unfold B D
    simp only [mul_add,mul_assoc,add_assoc]
  have hMprod (δ : ℝ) (hδ : δ∈Ioc 0 d) :
      (∫⁻ w,ENNReal.ofReal (M w^(p-δ)) ∂μ.prod σ) ≤
        (σ univ*B)+(σ univ*D)*(∫⁻ s in Ioi 1,exponentWeight g (p-1-δ) s) := by
    have hm : Measurable (fun w : Ω×Θ => ENNReal.ofReal (M w^(p-δ))) :=
      ENNReal.measurable_ofReal.comp (W.rootLimitMeas.pow_const _)
    rw [lintegral_prod _ hm.aemeasurable,lintegral_lintegral_swap hm.aemeasurable]
    refine (lintegral_mono (g:=fun _ => B+D*(∫⁻ s in Ioi 1,exponentWeight g (p-1-δ) s)) (hM δ hδ)).trans_eq ?_
    rw [lintegral_const,mul_comm _ (σ univ),mul_add]
    dsimp [D]
    simp only [mul_assoc]
  let z := max X (2/d)
  have hz : 2≤d*z := calc
    2 = d*(2/d) := by field_simp
    _ ≤ d*z := mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
  have hzX : X≤z := le_max_left _ _
  have hKf := kernel_zero_finite H hd hdX hzX hz
  have hJ := actual_critical_time_integrable H hp ha hd hdX hY hD₁ hD₂ hLoc hLarge hTest
  have hfB : B≠⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₀,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
  have hfD : D≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hB₂
  have hMix := actual_critical_mixture_integrable (μ.prod σ) H.meas hg W.rootLimitMeas
    (ENNReal.mul_ne_top (measure_ne_top _ _) hfB) (ENNReal.mul_ne_top (measure_ne_top _ _) hfD) hKf hJ hMprod
  have hR : 0<Real.exp z := Real.exp_pos _
  obtain ⟨B',hB',hsmall⟩ := compact_critical_cost_bound (R:=Real.exp z) hL hLp (by linarith : 0≤p)
  have hl := actual_critical_orlicz_integrable (μ.prod σ) H hd hdX hR
    (by rwa [Real.log_exp]) (by rwa [Real.log_exp]) hmono
    (Eventually.of_forall W.rootLimitNonneg) hB' hsmall hMix
  have hc : Measurable (fun w : Ω×Θ => criticalCost L p (M w)) := by
    unfold criticalCost
    have hMeas := W.rootLimitMeas
    have hLMeas := H.meas
    fun_prop
  rw [lintegral_prod _ hc.aemeasurable] at hl
  have hm := hL.measurable
  have hw : Measurable (fun ω => ∫⁻ θ,criticalCost L p (M (ω,θ)) ∂σ) :=
    Measurable.lintegral_prod_right' hc
  exact (ae_lt_top hw hl).mono (fun _ h => h.ne)

end BBMConvergent
