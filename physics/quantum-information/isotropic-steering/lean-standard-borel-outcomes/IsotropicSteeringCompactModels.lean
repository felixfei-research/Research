import IsotropicSteeringQuantizer
import IsotropicSteeringMomentTransport

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal CompactlySupported BoundedContinuousFunction ContinuousMap
noncomputable section
namespace IsotropicBorel

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem integral_quantized_tendsto (ν : Measure Y) [IsFiniteMeasure ν]
    (r : ℕ → Y → Y) (hr : ∀ n, Measurable (r n))
    (hd : ∀ n y, dist (r n y) y < ((n : ℝ)+1)⁻¹) (g : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ y,g y ∂(ν.map (r n))) atTop (𝓝 (∫ y,g y ∂ν)) := by
  have hm (n : ℕ) : (∫ y,g y ∂(ν.map (r n))) = ∫ y,g (r n y) ∂ν :=
    integral_map (hr n).aemeasurable g.continuous.aestronglyMeasurable
  have hg := g.integrable (μ:=ν)
  have hgi (n : ℕ) : Integrable (fun y=>g (r n y)) ν :=
    (integrable_map_measure g.continuous.aestronglyMeasurable (hr n).aemeasurable).mp
      (g.integrable (μ:=ν.map (r n)))
  have hu := Metric.uniformContinuous_iff.mp (isCompact_univ.uniformContinuousOn_of_continuous
      g.continuous.continuousOn |> uniformContinuousOn_univ.mp)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (ν.real univ + 1)
  have hv : 0 ≤ ν.real univ := ENNReal.toReal_nonneg
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨d,hd0,hgmod⟩ := hu δ hδ
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [hseq.eventually_lt_const hd0] with n hn
  rw [hm, dist_eq_norm, ← integral_sub (hgi n) hg]
  calc
    _ ≤ δ * ν.real univ := norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun y => le_of_lt (by
        simpa only [dist_eq_norm] using hgmod ((hd n y).trans hn)))
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
      linarith

theorem compact_measure_ext (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : Y →ᵇ ℝ, (∫ y,g y ∂μ) = ∫ y,g y ∂ν) : μ = ν :=
  congrArg (fun p : FiniteMeasure Y => (p : Measure Y))
    (FiniteMeasure.ext_of_forall_integral_eq (μ:=⟨μ,inferInstance⟩) (ν:=⟨ν,inferInstance⟩) h)

theorem labelMoment_integral (ν : Measure (X × Y)) (w : C(X,ℝ≥0))
    (g : Y →ᵇ ℝ) :
    (∫ y,g y ∂labelMoment (fun x => (w x : ℝ≥0∞)) ν) =
      ∫ p,(w p.1 : ℝ)*g p.2 ∂ν := by
  unfold labelMoment
  rw [integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
  exact integral_withDensity_eq_integral_smul (w.continuous.measurable.comp measurable_fst) _

theorem labelMoment_finite (ν : Measure (X × Y)) [IsFiniteMeasure ν] (w : C(X,ℝ≥0)) :
    IsFiniteMeasure (labelMoment (fun x => (w x : ℝ≥0∞)) ν) := by
  obtain ⟨b,hb⟩ := (isCompact_univ.image w.continuous).bddAbove
  let c (x : X × Y) : ℝ≥0∞ := w x.1
  haveI : IsFiniteMeasure (ν.withDensity c) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hcb : ∀ p, c p ≤ (b : ℝ≥0∞) := fun p =>
      ENNReal.coe_le_coe.mpr (hb ⟨p.1,mem_univ _,rfl⟩)
    apply lt_of_le_of_lt (lintegral_mono hcb)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  exact inferInstanceAs (IsFiniteMeasure ((ν.withDensity c).map Prod.snd))

theorem compact_outcome_joint {I : Type*} (μ : Measure X) [IsProbabilityMeasure μ]
    (w : I → C(X,ℝ≥0)) (τ : I → Measure Y) [∀ i, IsFiniteMeasure (τ i)]
    (hfin : ∀ (N : ℕ) (q : Y → Fin N), Measurable q →
      ∃ ν : Measure (X × Fin N), IsProbabilityMeasure ν ∧ ν.map Prod.fst = μ ∧
        ∀ i, labelMoment (fun x=>(w i x : ℝ≥0∞)) ν = (τ i).map q) :
    ∃ ν : Measure (X × Y), IsProbabilityMeasure ν ∧ ν.map Prod.fst = μ ∧
      ∀ i, labelMoment (fun x=>(w i x : ℝ≥0∞)) ν = τ i := by
  classical
  have e (n : ℕ) : 0 < ((n : ℝ)+1)⁻¹ := inv_pos.mpr (by positivity)
  choose N q c hq hc using fun n=>finite_measurable_quantizer (Y:=Y) (e n)
  choose η hη hfst hm using fun n=>hfin (N n) (q n) (hq n)
  let j (n : ℕ) : X × Fin (N n) → X × Y := fun p=>(p.1,c n p.2)
  have hcm (n : ℕ) : Measurable (c n) := measurable_of_finite _
  have hj (n : ℕ) : Measurable (j n) := measurable_fst.prodMk ((hcm n).comp measurable_snd)
  let ρ (n : ℕ) := (η n).map (j n)
  have hρ (n : ℕ) : IsProbabilityMeasure (ρ n) := by
    haveI := hη n
    exact Measure.isProbabilityMeasure_map (hj n).aemeasurable
  have hρfst (n : ℕ) : (ρ n).map Prod.fst = μ := by
    dsimp only [ρ]
    rw [Measure.map_map measurable_fst (hj n)]
    exact hfst n
  have hρmom (n : ℕ) (i : I) :
      labelMoment (fun x=>(w i x : ℝ≥0∞)) (ρ n) = (τ i).map (c n ∘ q n) := by
    dsimp only [ρ,j]
    have hw : Measurable (fun x => (w i x : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp (w i).continuous.measurable
    rw [labelMoment_map _ hw _ (hcm n),
      hm,Measure.map_map (hcm n) (hq n)]
  obtain ⟨L,ν,hL,hLat,hν,hweak⟩ := compact_joint_probability_weak_filter ρ hρ
  letI : L.NeBot := hL
  letI : IsProbabilityMeasure ν := hν
  refine ⟨ν,hν,?_ ,fun i=>?_⟩
  · apply compact_measure_ext
    intro g
    let G : C_c(X × Y,ℝ) := ⟨⟨fun p=>g p.1,g.continuous.comp continuous_fst⟩,
      isClosed_closure.isCompact⟩
    have htest (σ : Measure (X × Y)) :
        (∫ p,G p ∂σ) = ∫ x,g x ∂σ.map Prod.fst :=
      (integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable).symm
    have he (n : ℕ) : (∫ p,G p ∂ρ n) = ∫ x,g x ∂μ := by rw [htest,hρfst]
    rw [← htest]
    exact tendsto_nhds_unique (hweak G) (tendsto_const_nhds.congr fun n=>(he n).symm)
  · haveI := labelMoment_finite ν (w i)
    apply compact_measure_ext
    intro g
    let G : C_c(X × Y,ℝ) :=
      ⟨⟨fun p=>(w i p.1 : ℝ)*g p.2,
        (NNReal.continuous_coe.comp ((w i).continuous.comp continuous_fst)).mul
          (g.continuous.comp continuous_snd)⟩,isClosed_closure.isCompact⟩
    have he (n : ℕ) : (∫ y,g y ∂(τ i).map (c n ∘ q n)) = ∫ p,G p ∂ρ n := by
      rw [← hρmom, labelMoment_integral]
      rfl
    have ht := integral_quantized_tendsto (τ i) (fun n=>c n ∘ q n)
      (fun n=>(hcm n).comp (hq n)) (fun n y=>by simpa [dist_comm] using hc n y) g
    rw [labelMoment_integral]
    exact tendsto_nhds_unique (hweak G) ((ht.mono_left hLat).congr he)

#print axioms compact_outcome_joint
end IsotropicBorel
