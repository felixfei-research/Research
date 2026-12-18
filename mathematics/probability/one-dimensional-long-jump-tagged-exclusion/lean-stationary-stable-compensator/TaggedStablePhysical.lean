import TaggedStableUniform
open Set Finset MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace TaggedStable
open TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

noncomputable def physicalLevyIntegrand (α θ cPlus cMinus x : ℝ) : ℂ :=
  wave θ x * (Ioi (0:ℝ)).indicator (fun _ => (cPlus:ℂ)) x / ((|x|^(1+α):ℝ):ℂ) +
  wave θ x * (Iio (0:ℝ)).indicator (fun _ => (cMinus:ℂ)) x / ((|x|^(1+α):ℝ):ℂ)

theorem integrable_stable_density {α θ : ℝ} (hα1 : 1<α) (hα2 : α<2) :
    IntegrableOn (stableDensity α θ) (Ioi (0:ℝ)) :=
  (integrable_cell_envelope hα1 hα2).mono' (measurable_stableDensity α θ).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hx => cell_point_domination hα1 hx le_rfl))

theorem reflected_stable_density_integrable {α θ : ℝ} (hα1 : 1<α) (hα2 : α<2) :
    IntegrableOn (fun x : ℝ => stableDensity α θ (-x)) (Iio (0:ℝ)) := by
  have pre : (fun x : ℝ => -x) ⁻¹' Ioi (0:ℝ)=Set.Iio (0:ℝ) := by ext; simp
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg _
  have hi : IntegrableOn (stableDensity α θ) (Ioi (0:ℝ)) := integrable_stable_density hα1 hα2
  have hE : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hh := (hneg.integrableOn_comp_preimage (s := Ioi (0:ℝ))
    (f := stableDensity α θ) hE).2 hi
  simpa only [Function.comp_def,pre] using hh

theorem wave_reflection (θ x : ℝ) : wave θ x=wave (-θ) (-x) := by
  simp only [wave,wavePhase,neg_mul_neg]

theorem physical_stable_integral {ρ α θ cPlus cMinus : ℝ} (hα1 : 1<α) (hα2 : α<2) :
    Integrable (physicalLevyIntegrand α θ cPlus cMinus) ∧
    ((1-ρ:ℝ):ℂ)*(∫ x : ℝ,physicalLevyIntegrand α θ cPlus cMinus x) =
      stableLimitExponent ρ α θ cPlus cMinus := by
  let g := (Ioi (0:ℝ)).indicator (fun x => (cPlus:ℂ)*stableDensity α θ x)
  let h := (Iio (0:ℝ)).indicator (fun x => (cMinus:ℂ)*stableDensity α (-θ) (-x))
  have he : physicalLevyIntegrand α θ cPlus cMinus = fun x => g x+h x := by
    funext x
    by_cases hp : 0<x
    · have hn : ¬x<0 := not_lt.mpr hp.le
      simp [physicalLevyIntegrand,g,h,Set.indicator_apply, hp, hn,
        stableDensity,abs_of_pos hp, mul_div_assoc, mul_comm]
    · by_cases hn : x<0
      · simp [physicalLevyIntegrand,g,h,Set.indicator_apply, hn, hp,
          stableDensity,abs_of_neg hn, mul_div_assoc, mul_comm]
        rw [wave_reflection θ x]
        exact Or.inl rfl
      · simp [physicalLevyIntegrand,g,h,Set.indicator_apply, hp, hn]
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrable_stable_density hα1 hα2).const_mul _)
  have hh : Integrable h := (integrable_indicator_iff measurableSet_Iio).mpr
    ((reflected_stable_density_integrable hα1 hα2).const_mul _)
  have hn : (∫ x in Iio (0:ℝ),stableDensity α (-θ) (-x)) =
      ∫ x in Ioi (0:ℝ),stableDensity α (-θ) x := by
    rw [←integral_Iic_eq_integral_Iio]
    simpa using integral_comp_neg_Iic (0:ℝ) (stableDensity α (-θ))
  rw [he]
  refine ⟨hg.add hh,?_⟩
  rw [integral_add hg hh]
  dsimp only [g,h,stableLimitExponent]
  rw [integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Iio,
    integral_const_mul,integral_const_mul,hn]

theorem actual_stable_compensator_levy_limit
    (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    {α θ cPlus cMinus H : ℝ} (hα1 : 3/2≤α) (hα2 : α<2) (hH : 0≤H)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∀ᶠ T : ℝ in atTop, ∃ bad : Set Ω, MeasurableSet bad ∧ μ.real bad < δ ∧
      ∀ ω ∉ bad, ∀ t∈Icc 0 H,
        ‖actualStableCompensator η α θ cPlus cMinus T t ω -
          (t:ℂ)*(((1-ρ:ℝ):ℂ)*(∫ x : ℝ,physicalLevyIntegrand α θ cPlus cMinus x))‖ < ε := by
  rw [(physical_stable_integral (by linarith : 1<α) hα2).2]
  exact actual_stable_compensator_uniform_in_probability η h0 h1 hα1 hα2 hH hε hδ

theorem actual_stable_compensator_mean (η : StationarySignOccupations μ ρ)
    (h0 : 0≤ρ) (h1 : ρ≤1) {α θ cPlus cMinus T t : ℝ}
    (hα : 1<α) (hT : 0<T) (ht : 0≤t) :
    (∫ ω,actualStableCompensator η α θ cPlus cMinus T t ω ∂μ) =
      (t:ℂ)*stableMeanExponent ρ α θ cPlus cMinus T := by
  let A := stableScale α T
  let ν := volume.restrict (Icc 0 (T*t))
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Icc]⟩
  have hA : 0<A := Real.rpow_pos_of_pos hT _
  have hSide d φ :
      Integrable (fun ω => ∫ s,signedWeighted η (powerJump α φ A) ρ d (s,ω) ∂ν) μ ∧
      (∫ ω,∫ s,signedWeighted η (powerJump α φ A) ρ d (s,ω) ∂ν ∂μ)=0 := by
    let a := powerJump α φ A
    let f (s : ℝ) (ω : Ω) := signedWeighted η a ρ d (s,ω)
    have ha := stable_jump_norm_summable (θ:=φ) hα hA
    have hF : Integrable (Function.uncurry f) (ν.prod μ) :=
      Integrable.of_bound (measurable_weighted η a ha h0 h1 d).aestronglyMeasurable
        (∑' n,‖a n‖) (Eventually.of_forall (weighted_norm η a ha h0 h1 d))
    have hm s : (∫ ω,f s ω ∂μ)=0 := by
      exact stationary_centered_series_mean a (fun n ω => η.value d n (s,ω)) ρ h0 h1 ha
        (fun n => (η.measurable_value d n).comp (measurable_const.prodMk measurable_id))
        (fun n => Eventually.of_forall (fun ω => η.binary_value d n (s,ω))) (fun n => η.mean d n s)
    change Integrable (fun ω => ∫ s,f s ω ∂ν) μ ∧ (∫ ω,∫ s,f s ω ∂ν ∂μ)=0
    refine ⟨hF.integral_prod_right,?_⟩
    rw [←integral_integral_swap hF]
    simp [hm]
  have ep (ω : Ω) : actualStableCompensator η α θ cPlus cMinus T t ω =
      (cPlus:ℂ)*(∫ s,signedWeighted η (powerJump α θ A) ρ true (s,ω) ∂ν)+
      (cMinus:ℂ)*(∫ s,signedWeighted η (powerJump α (-θ) A) ρ false (s,ω) ∂ν)+
      (t:ℂ)*stableMeanExponent ρ α θ cPlus cMinus T :=
    sub_eq_iff_eq_add.mp (actual_stable_compensator_decompose η h0 h1 hα hT ht ω)
  obtain ⟨hip,hep⟩ := hSide true θ
  obtain ⟨him,hem⟩ := hSide false (-θ)
  simp_rw [ep]
  have hp : Integrable (fun ω => (cPlus:ℂ)*(∫ s,signedWeighted η (powerJump α θ A) ρ true (s,ω) ∂ν)) μ :=
    hip.const_mul _
  have hm : Integrable (fun ω => (cMinus:ℂ)*(∫ s,signedWeighted η (powerJump α (-θ) A) ρ false (s,ω) ∂ν)) μ :=
    him.const_mul _
  have hb : Integrable (fun ω =>
    (cPlus:ℂ)*(∫ s,signedWeighted η (powerJump α θ A) ρ true (s,ω) ∂ν)+
      (cMinus:ℂ)*(∫ s,signedWeighted η (powerJump α (-θ) A) ρ false (s,ω) ∂ν)) μ :=
    hp.add hm
  rw [integral_add hb (integrable_const _),integral_add hp hm,
    integral_const_mul,integral_const_mul,hep,hem]
  simp

end TaggedStable
