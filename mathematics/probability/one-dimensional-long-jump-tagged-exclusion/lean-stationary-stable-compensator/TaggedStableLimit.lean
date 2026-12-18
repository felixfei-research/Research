import TaggedStableOccupation
open Set Finset MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace TaggedStable
open TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

noncomputable def stableScale (α T : ℝ) : ℝ := T^(1/α)
noncomputable def stableLimitExponent (ρ α θ cPlus cMinus : ℝ) : ℂ :=
  ((1-ρ:ℝ):ℂ)*((cPlus:ℂ)*(∫ x in Ioi (0:ℝ),stableDensity α θ x) +
    (cMinus:ℂ)*(∫ x in Ioi (0:ℝ),stableDensity α (-θ) x))
noncomputable def stableMeanExponent (ρ α θ cPlus cMinus T : ℝ) : ℂ :=
  (T:ℂ)*((1-ρ:ℝ):ℂ)*((cPlus:ℂ)*(∑' n,powerJump α θ (stableScale α T) n) +
    (cMinus:ℂ)*(∑' n,powerJump α (-θ) (stableScale α T) n))

noncomputable def actualStableCompensator (η : StationarySignOccupations μ ρ)
    (α θ cPlus cMinus T t : ℝ) (ω : Ω) : ℂ :=
  ∫ s in Icc 0 (T*t),
    (cPlus:ℂ)*signedWeighted η (powerJump α θ (stableScale α T)) 1 true (s,ω) +
    (cMinus:ℂ)*signedWeighted η (powerJump α (-θ) (stableScale α T)) 1 false (s,ω)

theorem stable_mean_limit {α ρ θ cPlus cMinus : ℝ} (hα1 : 1<α) (hα2 : α<2) :
    Tendsto (stableMeanExponent ρ α θ cPlus cMinus) atTop
      (𝓝 (stableLimitExponent ρ α θ cPlus cMinus)) := by
  have hα0 : 0<α := by linarith
  have hscale : Tendsto (stableScale α) atTop atTop := tendsto_rpow_atTop (by positivity : 0<1/α)
  have hh (φ : ℝ) := (scaled_stable_one_sided_exponent (θ:=φ) hα1 hα2).comp hscale
  have hv (φ : ℝ) : Tendsto (fun T : ℝ => (T:ℂ)*(∑' n,powerJump α φ (stableScale α T) n))
       atTop (𝓝 (∫ x in Ioi (0:ℝ),stableDensity α φ x)) := by
    refine (hh φ).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hs : (stableScale α T)^α=T := by
      rw [stableScale,←Real.rpow_mul hT.le,show 1/α*α=1 by field_simp,Real.rpow_one]
    simp [Function.comp_def,hs]
  have h := (((hv θ).const_mul (cPlus:ℂ)).add ((hv (-θ)).const_mul (cMinus:ℂ))).const_mul ((1-ρ:ℝ):ℂ)
  apply h.congr'
  filter_upwards with T
  simp only [stableMeanExponent]
  ring

theorem stable_ratio_zero {α H : ℝ} (hα1 : 3/2≤α) (hα2 : α<2) :
    Tendsto (fun T : ℝ => T*H/(stableScale α T)^(fluctuationExponent α)) atTop (𝓝 0) := by
  let q := fluctuationExponent α
  have hα0 : 0<α := by linarith
  have hq : α<q := by dsimp [q,fluctuationExponent]; linarith
  have hpos : 0<q/α-1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hα0).mpr (by simpa using hq)
  have hd := (tendsto_rpow_neg_atTop hpos).const_mul H
  apply (show Tendsto (fun T : ℝ => H*T^(-(q/α-1))) atTop (𝓝 0) from by simpa using hd).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  change H*T^(-(q/α-1)) = T*H/(stableScale α T)^q
  rw [stableScale,←Real.rpow_mul hT.le,show 1/α*q=q/α by ring,
    show -(q/α-1)=1-q/α by ring,Real.rpow_sub hT,Real.rpow_one]
  ring

theorem actual_stable_compensator_decompose (η : StationarySignOccupations μ ρ)
    (h0 : 0≤ρ) (h1 : ρ≤1) {α θ cPlus cMinus T t : ℝ} (hα1 : 1<α)
    (hT : 0<T) (ht : 0≤t) (ω : Ω) :
    actualStableCompensator η α θ cPlus cMinus T t ω -
      (t:ℂ)*stableMeanExponent ρ α θ cPlus cMinus T =
      (cPlus:ℂ)*(∫ s in Icc 0 (T*t),signedWeighted η (powerJump α θ (stableScale α T)) ρ true (s,ω)) +
      (cMinus:ℂ)*(∫ s in Icc 0 (T*t),signedWeighted η (powerJump α (-θ) (stableScale α T)) ρ false (s,ω)) := by
  let A := stableScale α T
  let B := T*t
  let ν := volume.restrict (Icc 0 B)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Icc]⟩
  have hA : 0<A := Real.rpow_pos_of_pos hT _
  have hB : 0≤B := mul_nonneg hT.le ht
  have ha (φ : ℝ) := stable_jump_norm_summable (θ:=φ) hα1 hA
  have hi (d : Bool) (φ : ℝ) : Integrable (fun s => signedWeighted η (powerJump α φ A) 1 d (s,ω)) ν :=
    Integrable.of_bound (((measurable_weighted η _ (ha φ) zero_le_one le_rfl d).comp
      (measurable_id.prodMk measurable_const : Measurable (fun s : ℝ => (s,ω)))).aestronglyMeasurable)
      (∑' n,‖powerJump α φ A n‖)
      (Eventually.of_forall (fun s => weighted_norm η _ (ha φ) zero_le_one le_rfl d (s,ω)))
  unfold actualStableCompensator
  rw [integral_add ((hi true θ).const_mul _) ((hi false (-θ)).const_mul _),
    integral_const_mul,integral_const_mul,
    weighted_time_decompose η _ (ha θ) h0 h1 true hB ω,
    weighted_time_decompose η _ (ha (-θ)) h0 h1 false hB ω]
  unfold stableMeanExponent
  dsimp only [A,B]
  push_cast
  ring

end TaggedStable
