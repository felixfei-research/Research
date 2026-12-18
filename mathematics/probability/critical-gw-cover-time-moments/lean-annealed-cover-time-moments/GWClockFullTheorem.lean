import GWClockWeakTransfer

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set Filter Topology
noncomputable section
namespace GWCover

def scaledCoupling {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0) (ret : Bool) :
    Measure (ℝ≥0×ℝ≥0) :=
  Measure.map (fun z : ℝ≥0×ℝ≥0 => (σ*z.1,σ*z.2)) (completionCoupling (n:=n) offspring ret)

theorem scaledCoupling_fst {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0) (ret : Bool) :
    Measure.map Prod.fst (scaledCoupling (n:=n) offspring σ ret) =
      scaledCompletion (n:=n) offspring σ ret false := by
  simp only [scaledCoupling, scaledCompletion, Bool.false_eq_true, if_false]
  rw [Measure.map_map (by fun_prop) (by fun_prop),←coupling_fst,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem scaledCoupling_snd {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0) (ret : Bool) :
    Measure.map Prod.snd (scaledCoupling (n:=n) offspring σ ret) =
      scaledCompletion (n:=n) offspring σ ret true := by
  simp only [scaledCoupling, scaledCompletion, if_true]
  rw [Measure.map_map (by fun_prop) (by fun_prop),←coupling_snd,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem scaledCoupling_probability {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0) (ret : Bool)
    (h : IsProbabilityMeasure (scaledCompletion (n:=n) offspring σ ret false)) :
    IsProbabilityMeasure (scaledCoupling (n:=n) offspring σ ret) := by
  constructor
  have hh := h.measure_univ
  rw [←scaledCoupling_fst,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ] at hh
  exact hh

theorem scaledCoupling_second {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0) (ret : Bool) :
    (∫⁻ z,ENNReal.ofReal (dist z.1 z.2 ^2) ∂scaledCoupling (n:=n) offspring σ ret) =
      (σ:ℝ≥0∞)^2 * (ENNReal.ofReal (normalizedStepScale n)⁻¹ *
        ∫⁻ x,(x:ℝ≥0∞) ∂annealedStepLaw (n:=n) offspring ret) := by
  rw [scaledCoupling,lintegral_map (by fun_prop) (by fun_prop),←coupling_second_exact]
  have he (z : ℝ≥0×ℝ≥0) : ENNReal.ofReal (dist (σ*z.1) (σ*z.2)^2) =
      (σ:ℝ≥0∞)^2 * ENNReal.ofReal (((z.2:ℝ)-(z.1:ℝ))^2) := by
    rw [NNReal.dist_eq,NNReal.coe_mul,NNReal.coe_mul,←mul_sub,abs_mul,
      abs_of_nonneg (NNReal.coe_nonneg _),mul_pow,sq_abs,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
    congr 2
    ring
  simp_rw [he]
  rw [lintegral_const_mul'' _ (by fun_prop)]

theorem actual_clock_scaled_squared_difference_tends_zero
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) (offspring : ℕ→ℝ≥0∞) (σ : ℝ≥0)
    (ret : Bool) (B : ℝ≥0∞) (hB : B<⊤)
    (hStep : ∀ i,(∫⁻ x,(x:ℝ≥0∞) ∂annealedStepLaw (n:=size i) offspring ret)≤B) :
    Tendsto (fun i=>(∫⁻ z,ENNReal.ofReal (dist z.1 z.2 ^2) ∂scaledCoupling (n:=size i) offspring σ ret))
      atTop (𝓝 0) := by
  have hScale (i : ℕ) : ((size i+1:ℕ):ℝ)≤normalizedStepScale (size i) := by
    unfold normalizedStepScale
    exact le_mul_of_one_le_right (by positivity) ((show 1≤Real.sqrt (size i+1:ℕ) by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤(size i+1:ℕ) by exact_mod_cast (show 1≤size i+1 by omega))))
  have hInv : Tendsto (fun i=>ENNReal.ofReal ((1:ℝ)/(size i+1))) atTop (𝓝 0) := by
    have hh : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hh.comp hSize)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i=>(σ:ℝ≥0∞)^2*(ENNReal.ofReal ((1:ℝ)/(size i+1))*B)) atTop (𝓝 0) by
      have hh := ENNReal.Tendsto.const_mul (a:=(σ:ℝ≥0∞)^2) (ENNReal.Tendsto.mul_const (b:=B) hInv (Or.inr hB.ne))
        (Or.inr (show (σ:ℝ≥0∞)^2≠⊤ from (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne))
      simpa using hh) (fun _=>zero_le _) 
  intro i
  dsimp only
  rw [scaledCoupling_second]
  gcongr
  · rw [one_div]
    exact inv_anti₀ (by positivity) (by simpa using hScale i)
  · exact hStep i

theorem actual_clock_transfer
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0)
    (ret : Bool) (μ ν : ℕ→ProbabilityMeasure ℝ≥0) (ρ : ProbabilityMeasure ℝ≥0)
    (hμ : ∀ i,(μ i:Measure ℝ≥0)=scaledCompletion (n:=size i) offspring σ ret false)
    (hν : ∀ i,(ν i:Measure ℝ≥0)=scaledCompletion (n:=size i) offspring σ ret true)
    (B : ℝ≥0∞) (hB : B<⊤)
    (hStep : ∀ i,(∫⁻ x,(x:ℝ≥0∞) ∂annealedStepLaw (n:=size i) offspring ret)≤B) :
    Tendsto μ atTop (𝓝 ρ) ↔ Tendsto ν atTop (𝓝 ρ) := by
  let π (i : ℕ) := scaledCoupling (n:=size i) offspring σ ret
  have hπ (i : ℕ) : IsProbabilityMeasure (π i) :=
    scaledCoupling_probability offspring σ ret (by rw [←hμ]; infer_instance)
  have hf (i : ℕ) : Measure.map Prod.fst (π i)=(μ i:Measure ℝ≥0) := by
    rw [hμ]; exact scaledCoupling_fst _ _ _
  have hg (i : ℕ) : Measure.map Prod.snd (π i)=(ν i:Measure ℝ≥0) := by
    rw [hν]; exact scaledCoupling_snd _ _ _
  have hSecond := actual_clock_scaled_squared_difference_tends_zero size hSize offspring σ ret B hB hStep

  constructor
  · intro h
    exact weak_of_clock_couplings μ ν ρ π hπ hf hg h hSecond
  · intro h
    let π' i := Measure.map Prod.swap (π i)
    have hp' (i : ℕ) : IsProbabilityMeasure (π' i) := by
      letI := hπ i
      exact Measure.isProbabilityMeasure_map (by fun_prop)
    apply weak_of_clock_couplings ν μ ρ π' hp' ?_ ?_ h ?_
    · intro i
      unfold π'
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact hg i
    · intro i
      unfold π'
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact hf i
    · have hh (i : ℕ) :
          (∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^2) ∂π' i) =
            ∫⁻ z,ENNReal.ofReal (dist z.1 z.2 ^2) ∂π i := by
        rw [show π' i=Measure.map Prod.swap (π i) from rfl,lintegral_map (by fun_prop) (by fun_prop)]
        apply lintegral_congr
        intro z
        exact congrArg (fun r : ℝ=>ENNReal.ofReal (r^2)) (dist_comm _ _)
      simpa only [hh] using hSecond

#print axioms scaledCoupling_second
#print axioms actual_clock_scaled_squared_difference_tends_zero
#print axioms actual_clock_transfer
theorem actual_gw_annealed_both_clocks_same_limit
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0)
    (hp : ∑' j,offspring j=1) (hPos : ∀ i,totalMass (n:=size i) offspring≠0)
    (a b c bD d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hbD : 0≤bD) (hd : 0≤d)
    (fringe : ∀ i, FringePrior offspring (size i) a b c)
    (H : ℕ → ℝ≥0∞) (hHfin : ∀ q,H q<⊤)
    (height : ∀ i q, (∫⁻ x : Word (size i),
      ENNReal.ofReal (((wordHeight x 0:ℝ)/Real.sqrt (size i+1:ℕ))^q) ∂treeLaw offspring)≤H q)
    (G : ∀ i,Word (size i) → ℝ)
    (gNonneg : ∀ i x, GoodWord x → size i≠0 → 0≤G i x)
    (dudley : ∀ i x, GoodWord x → size i≠0 → G i x≤bD*
      (∫ u in (0:ℝ)..Real.sqrt (normalizedDiameter x),entropyIntegrand (continuousCover x) u))
    (dlp : ∀ i x, GoodWord x → size i≠0 → worstCoverMean x≤
      ENNReal.ofReal (normalizedStepScale (size i)*(d*G i x^2)))
    (ret : Bool) (clockLawSeq : ℕ→ProbabilityMeasure ℝ≥0)
    (hClockLaw : ∀ i,(clockLawSeq i:Measure ℝ≥0)=scaledCompletion (n:=size i) offspring σ ret true)
    (limit : ProbabilityMeasure ℝ≥0) (weak : Tendsto clockLawSeq atTop (𝓝 limit))
    (q : ℝ) (hq : 1≤q) :
    (∫⁻ x,(x:ℝ≥0∞)^q ∂(limit:Measure ℝ≥0))<⊤ ∧
    ∀ clock : Bool,
      Tendsto (fun i=>(∫⁻ x,(x:ℝ≥0∞)^q ∂scaledCompletion (n:=size i) offspring σ ret clock).toReal)
        atTop (𝓝 ((∫⁻ x,(x:ℝ≥0∞)^q ∂(limit:Measure ℝ≥0)).toReal)) := by
  let K := 2*a*c+16*a*b
  have hK : 0≤K := by dsimp [K]; positivity
  let D : ℝ≥0∞ := 1+2^2*H 2
  have hD : D<⊤ :=
    ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.mul_lt_top (by norm_num) (hHfin _)⟩
  let B : ℝ≥0∞ := ENNReal.ofReal (momentConstant 1 * 16^1) *
       (annealedConstant bD d 1 * (D+1+ENNReal.ofReal (17+32*K)*2)+1)
  have hB : B<⊤ := by
    dsimp [B]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (annealedConstant_lt_top _ _ _) (ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hD,by norm_num⟩,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)⟩),
        by norm_num⟩)
  have hStep (i : ℕ) : (∫⁻ x,(x:ℝ≥0∞) ∂annealedStepLaw (n:=size i) offspring ret)≤B := by
    have hN (x : Word (size i)) : 0≤namedGFF (G i) x := by
      unfold namedGFF
      split
      · rename_i hx
        exact gNonneg i x hx.1 hx.2
      · rfl
    simpa only [B,pow_one, mul_one, Nat.mul_one] using
      annealed_step_moment_uniform offspring hp (hPos i) ret K bD d hK hbD hd
        (namedGFF (G i)) hN (named_dudley_extend _ _ hbD (dudley i))
        (named_dlp_extend _ _ (dlp i)) (actual_tall_of_prior offspring hp (hPos i) a b c ha hb hc (fringe i))
        1 (by omega) D (actual_diameter_moment offspring hp (hPos i) 2 (H 2) (height i 2))
  let step (i : ℕ) : ProbabilityMeasure ℝ≥0 :=
    ⟨scaledCompletion (n:=size i) offspring σ ret false,
      scaledCompletion_probability offspring σ ret false hp (hPos i)
      (fun x=>(named_dlp_extend _ _ (dlp i) x).trans_lt ENNReal.ofReal_lt_top)⟩
  have hWeakStep := (actual_clock_transfer size hSize offspring σ ret step clockLawSeq limit
    (fun _=>rfl) hClockLaw B hB hStep).mpr weak
  have hs := actual_gw_annealed_cover_return_moments size offspring σ hp hPos
    a b c bD d ha hb hc hbD hd fringe H hHfin height G gNonneg dudley dlp ret false step (fun _=>rfl) limit hWeakStep q hq
  have ht := actual_gw_annealed_cover_return_moments size offspring σ hp hPos
    a b c bD d ha hb hc hbD hd fringe H hHfin height G gNonneg dudley dlp ret true clockLawSeq hClockLaw limit weak q hq
  exact ⟨hs.1,fun clock=>Bool.casesOn clock hs.2 ht.2⟩

#print axioms actual_gw_annealed_both_clocks_same_limit
end GWCover
