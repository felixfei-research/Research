import ZwartStationaryCompose
open Finset Set MeasureTheory Filter Topology
open scoped ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

noncomputable def clippedMean (ν : Measure ℝ) (b : ℝ) : ℝ := ∫ x, min b x ∂ν

theorem clipped_means (ν : Measure ℝ) (hν : Integrable id ν)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (hbTop : Tendsto b atTop atTop) :
    (∀ n, clippedMean ν (b n) ≤ ∫ x, x ∂ν) ∧
      Tendsto (fun n => clippedMean ν (b n)) atTop (𝓝 (∫ x, x ∂ν)) := by
  have hbound (n : ℕ) (x : ℝ) : ‖min (b n) x‖ ≤ ‖id x‖ := by
    simp only [Real.norm_eq_abs,id_eq]
    rw [min_def]
    split
    · rename_i h
      rw [abs_of_nonneg (hb n),abs_of_nonneg ((hb n).trans h)]
      exact h
    · exact le_rfl
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => min (b n) x) ν :=
    ((continuous_const.min continuous_id).stronglyMeasurable).aestronglyMeasurable
  have hInt (n : ℕ) : Integrable (fun x => min (b n) x) ν :=
    hν.norm.mono' (hmeas n) (Eventually.of_forall (hbound n))
  constructor
  · exact fun n => integral_mono (hInt n) hν (fun x => min_le_right _ _)
  · exact tendsto_integral_of_dominated_convergence _ hmeas hν.norm
      (fun n => Eventually.of_forall (hbound n))
      (Eventually.of_forall fun x => tendsto_const_nhds.congr'
        ((hbTop.eventually (eventually_ge_atTop x)).mono fun _ h => (min_eq_right h).symm))

structure CoarseQueueInputs (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (U r : ℕ → ℝ)
    (e : ℝ) where
  grid : ℕ → Finset ℝ
  cardConst : ℝ
  card_nonneg : 0 ≤ cardConst
  card_bound : ∀ᶠ n in atTop, ((grid n).card : ℝ) ≤ cardConst*r n
  hoeffdingRate : ℝ
  hoeffding_pos : 0 < hoeffdingRate
  lower_tail : ∀ᶠ n in atTop, ∀ s ∈ grid n,
    μ n {x | ⌊r n⌋₊ ≤ ((X n x).active s).card ∧
      (X n x).workload s < e*((X n x).active s).card/2} ≤
      ENNReal.ofReal (Real.exp (-hoeffdingRate*(⌊r n⌋₊ : ℝ)))
  workload_tight : ∀ η > 0, ∃ w ≥ 0, ∀ᶠ n in atTop,
    μ n {x | ∃ t ∈ Set.Icc 0 (U n), w*r n < (X n x).workload t} ≤ ENNReal.ofReal η
  prior_grid_arrivals : ∀ η > 0, ∃ A ≥ 0, ∃ good : ℕ → Ω → Prop, ∀ᶠ n in atTop,
    μ n {x | ¬ good n x} ≤ ENNReal.ofReal η ∧
    ∀ x, good n x → ∀ t ∈ Set.Icc 0 (U n),
      ∃ s ∈ grid n, s ∈ Set.Icc 0 (U n) ∧ s ≤ t ∧
      (((X n x).arrivals s t).card : ℝ) ≤ A*r n

structure FineQueueInputs (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I)
    (T U r : ℕ → ℝ) (ν : Measure ℝ) (δ : ℝ) where
  grid : ℕ → Finset ℝ
  good : ℕ → Ω → Prop
  cardConst : ℝ
  card_nonneg : 0 ≤ cardConst
  card_bound : ∀ᶠ n in atTop, ((grid n).card : ℝ) ≤ cardConst*r n
  mesh : ∀ᶠ n in atTop, GridControls (X n) (grid n) (T n) (U n) (δ*r n) (δ*r n) (good n)
  modulus_and_arrivals : Tendsto (fun n => μ n {x | ¬ good n x}) atTop (𝓝 0)
  bernstein : ∀ M : ℕ → ℕ, ∀ c > 0, (∀ᶠ n in atTop, (M n:ℝ) ≤ c*r n) →
    ∀ α > 0, ∃ rate > 0, ∀ᶠ n in atTop, ∀ g ∈ grid n, μ n {x |
      capped (X n x) (U n) (M n) ∧ α*r n <
      |(X n x).truncMass (Real.sqrt (r n)) g -
        clippedMean ν (Real.sqrt (r n))*(((X n x).active g).card:ℝ)|} ≤
      ENNReal.ofReal (2*Real.exp (-rate*Real.sqrt (r n)))

theorem stationary_uniform_ssc_from_original_inputs
    (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (T U r rate : ℕ → ℝ)
    (ν σ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : Integrable id ν) (hσ : Integrable (fun y : ℝ => y^2) σ)
    (he : 0 < ∫ x, x ∂ν)
    {V Q : ℝ} (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hr : Tendsto r atTop atTop)
    (hrate : ∀ᶠ n in atTop, 0 ≤ rate n ∧ 0 ≤ U n ∧ rate n*U n ≤ V*(r n)^2)
    (law : ∀ n, KellyCampbell (μ n) (X n) ν σ (rate n) (U n))
    (initial_Kelly_count : ∀ᶠ n in atTop, ∀ K > 0,
      μ n {x | ((X n x).post K 0).Nonempty} ≤ ENNReal.ofReal (Q*r n*ν.real (Ioi K)))
    (independent_mark_count : ∀ᶠ n in atTop, ∀ K > 0,
      μ n {x | ((X n x).eligible K (U n)).Nonempty} ≤
        ENNReal.ofReal (stationIntensity (rate n) (U n) σ K))
    (coarse : CoarseQueueInputs μ X U r (∫ x, x ∂ν))
    (fine : ∀ δ > 0, FineQueueInputs μ X T U r ν δ) :
    ∀ ε > 0, Tendsto (fun n => μ n {x | ∃ t ∈ Set.Icc 0 (T n),
      ε*r n < |(X n x).workload t-(∫ x, x ∂ν)*(((X n x).active t).card:ℝ)|})
      atTop (𝓝 0) := by
  let b (n : ℕ) := Real.sqrt (r n)
  let e := ∫ x, x ∂ν
  have hb_nonneg (n : ℕ) : 0 ≤ b n := Real.sqrt_nonneg _
  have hb_inf : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (a^2))] with n h
    dsimp [b]
    exact le_trans (Real.le_sqrt_of_sq_le h) le_rfl
  have hmean := clipped_means ν hν b hb_nonneg hb_inf
  have cap := stationary_queue_tight_from_kelly_hoeffding μ X U U r he
    coarse.hoeffding_pos hr coarse.grid coarse.card_nonneg coarse.card_bound coarse.lower_tail
    coarse.workload_tight coarse.prior_grid_arrivals
  have hr' : ∀ᶠ n in atTop, 0 ≤ rate n ∧ 0 ≤ U n ∧ rate n*U n ≤ V*(r n)^2 ∧ b n < r n := by
    filter_upwards [hrate,hr.eventually (eventually_ge_atTop (2:ℝ))] with n hn hh
    refine ⟨hn.1,hn.2.1,hn.2.2,?_⟩
    dsimp [b]
    have hp := Real.sq_sqrt (show 0 ≤ r n by linarith)
    have hnr := Real.sqrt_nonneg (r n)
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt (r n)+r n by positivity)]
  have tail := physical_residual_tail μ X U r b rate ν σ hν hσ hV hQ hr hb_inf hr' law cap
    initial_Kelly_count independent_mark_count
  apply uniform_SSC_from_stationary_tail μ X T U r b (fun n => clippedMean ν (b n)) he
    (by filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with n hn;
        exact ⟨hn,hb_nonneg n,hmean.1 n⟩) hmean.2 tail cap
  intro δ hδ
  let F := fine δ hδ
  refine ⟨F.grid,F.good,F.mesh,F.modulus_and_arrivals,?_⟩
  intro M c hc hMc α hα
  obtain ⟨γ,hγ,h⟩ := F.bernstein M c hc hMc α hα
  refine ⟨fun n => ENNReal.ofReal (2*Real.exp (-γ*b n)),h,?_⟩
  have hrate' : ∀ᶠ n in atTop, γ*Real.sqrt (r n) ≤ γ*b n :=
    Eventually.of_forall fun _ => le_rfl
  simpa [neg_mul] using concentration_mesh_decay r (fun n => γ*b n) F.grid hγ
    F.card_nonneg (by norm_num : 0 ≤ (2:ℝ)) hr F.card_bound hrate'
end ZwartStationary
