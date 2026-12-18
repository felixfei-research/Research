import GWNamedInputs

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set Filter Topology
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def scaledCompletion {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0)
    (ret clock : Bool) : Measure ℝ≥0 :=
  Measure.map (fun x : ℝ≥0 => σ*x)
    (if clock then annealedClockLaw (n:=n) offspring ret
      else annealedStepLaw (n:=n) offspring ret)

theorem scaledCompletion_probability {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0)
    (ret clock : Bool) (hp : ∑' j,offspring j=1) (hn : totalMass (n:=n) offspring≠0)
    (hF : ∀ x : Word n,worstCoverMean x<⊤) :
    IsProbabilityMeasure (scaledCompletion (n:=n) offspring σ ret clock) := by
  cases clock
  · simp only [scaledCompletion, Bool.false_eq_true, if_false]
    letI := annealedStepLaw_isProbability offspring ret hp hn hF
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  · simp only [scaledCompletion, if_true]
    letI := annealedClockLaw_isProbability offspring ret hp hn hF
    exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem scaledCompletion_moment {n : ℕ} (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0)
    (ret clock : Bool) (q : ℕ) (hq : 0<q) (B : ℝ≥0∞)
    (hB : (∫⁻ x,(x:ℝ≥0∞)^q ∂annealedStepLaw (n:=n) offspring ret)≤B) :
    (∫⁻ x,(x:ℝ≥0∞)^q ∂scaledCompletion (n:=n) offspring σ ret clock)≤
      (σ:ℝ≥0∞)^q * (ENNReal.ofReal (((q+1:ℕ):ℝ)^q)*B) := by
  unfold scaledCompletion
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp only [ENNReal.coe_mul,mul_pow]
  rw [lintegral_const_mul'' _ (by fun_prop)]
  apply mul_le_mul_left'
  cases clock
  · have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (((q+1:ℕ):ℝ)^q) := by
      rw [←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact one_le_pow₀ (by exact_mod_cast (show 1≤q+1 by omega))
    exact hB.trans (by simpa using mul_le_mul_right' h1 B)
  · exact (annealed_clock_moment_le_step offspring ret q hq).trans (mul_le_mul_left' hB _)

theorem actual_gw_annealed_cover_return_moments
    (size : ℕ → ℕ) (offspring : ℕ → ℝ≥0∞) (σ : ℝ≥0)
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
    (ret clock : Bool) (laws : ℕ → ProbabilityMeasure ℝ≥0)
    (hLaws : ∀ i,(laws i:Measure ℝ≥0)=scaledCompletion (n:=size i) offspring σ ret clock)
    (limit : ProbabilityMeasure ℝ≥0) (weak : Tendsto laws atTop (𝓝 limit))
    (q : ℝ) (hq : 1≤q) :
    (∫⁻ x,(x:ℝ≥0∞)^q ∂(limit:Measure ℝ≥0))<⊤ ∧
    Tendsto (fun i=>(∫⁻ x,(x:ℝ≥0∞)^q ∂scaledCompletion (n:=size i) offspring σ ret clock).toReal)
      atTop (𝓝 ((∫⁻ x,(x:ℝ≥0∞)^q ∂(limit:Measure ℝ≥0)).toReal)) := by
  let k := ⌈2*q⌉₊
  have hk : 2*q≤k := Nat.le_ceil _
  have hk0 : 0<k := by
    by_contra! h
    have h' : (k:ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  let K := 2*a*c+16*a*b
  have hK : 0≤K := by dsimp [K]; positivity
  let D : ℝ≥0∞ := 1+2^(2*k)*H (2*k)
  have hD : D<⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) (hHfin _)⟩
  let B : ℝ≥0∞ := ENNReal.ofReal (momentConstant k * 16^k) *
        (annealedConstant bD d k * (D+1+ENNReal.ofReal (17+32*K)*2)+1)
  have hB : B<⊤ := by
    dsimp [B]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    apply ENNReal.add_lt_top.mpr
    refine ⟨ENNReal.mul_lt_top ?_ (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hD,by norm_num⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)⟩),by norm_num⟩
    exact annealedConstant_lt_top _ _ _
  have hStep (i : ℕ) :
      (∫⁻ x,(x:ℝ≥0∞)^k ∂annealedStepLaw (n:=size i) offspring ret)≤B := by
    apply annealed_step_moment_uniform offspring hp (hPos i) ret K bD d hK hbD hd
      (namedGFF (G i)) ?_ (named_dudley_extend _ _ hbD (dudley i))
      (named_dlp_extend _ _ (dlp i)) (actual_tall_of_prior offspring hp (hPos i) a b c ha hb hc (fringe i))
      k hk0 D (actual_diameter_moment offspring hp (hPos i) _ _ (height i (2*k)))
    intro x
    unfold namedGFF
    split
    · rename_i hx
      exact gNonneg i x hx.1 hx.2
    · rfl
  let B' := (σ:ℝ≥0∞)^k * (ENNReal.ofReal (((k+1:ℕ):ℝ)^k)*B)
  have hB' : B'<⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  have ht := real_power_moments_of_distribution laws limit weak q hq k hk B' hB' (fun i=>by
    rw [hLaws]
    exact scaledCompletion_moment offspring σ ret clock k hk0 B (hStep i))
  simpa only [hLaws] using ht

#print axioms scaledCompletion_probability
#print axioms scaledCompletion_moment
#print axioms actual_gw_annealed_cover_return_moments
end GWCover
