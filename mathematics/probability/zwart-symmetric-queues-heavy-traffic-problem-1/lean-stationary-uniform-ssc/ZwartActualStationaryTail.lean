import ZwartStationaryLimit
open Finset Set MeasureTheory Filter Topology
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

noncomputable def stationIntensity (rate T : ℝ) (σ : Measure ℝ) (K : ℝ) :=
  rate*T*σ.real (Ioi K)

structure KellyCampbell (μ : Measure Ω) (X : Ω → Trace I) (ν σ : Measure ℝ) (rate T : ℝ) where
  cap_measurable : ∀ M : ℕ, MeasurableSet {x | ((X x).active 0).card ≤ M}
  post_measurable : ∀ K : ℝ, Measurable fun x => (((X x).post K 0).card : ℝ)
  kelly_binomial_mgf : ∀ (M : ℕ) (K : ℝ),
    (∫⁻ x, ENNReal.ofReal (Real.exp (Real.log (3/2)*(((X x).post K 0).card : ℝ)))
      ∂μ.restrict {x | ((X x).active 0).card ≤ M}) ≤
    ENNReal.ofReal ((1+ν.real (Ioi K)/2)^M)
  marked_count_measurable : ∀ (K m : ℝ) (M : ℕ),
    Measurable fun x => (markedViolations (X x) K T m M : ℝ≥0∞)
  marked_campbell : ∀ (K m : ℝ) (M : ℕ),
    (∫⁻ x, (markedViolations (X x) K T m M : ℝ≥0∞) ∂μ) =
    ENNReal.ofReal (stationIntensity rate T σ K) * localFailure μ X K m M

theorem rare_threshold_lim (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (K T : ℕ → ℝ)
    (h0 : Tendsto (fun n => μ n {x | ((X n x).post (K n) 0).Nonempty}) atTop (𝓝 0))
    (ha : Tendsto (fun n => μ n {x | ((X n x).eligible (K n) (T n)).Nonempty}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {x | ∃ t ∈ Set.Icc 0 (T n),
      ((X n x).post (K n) t).Nonempty}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h0.add ha) (fun _ => bot_le) (fun n => rare_threshold (μ n) (X n)
      (K n) (T n) le_rfl le_rfl)

theorem stationary_tail_from_kelly_campbell
    (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (T r b rate : ℕ → ℝ)
    (ν σ : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable id ν) (J : ℕ → ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ 0 ≤ T n ∧ 0 ≤ rate n ∧ ZwartDyadic.K (r n) (J n) ≤ b n)
    (hInt : Tendsto (fun n => ∫ u in Ioi (ZwartDyadic.K (r n) (J n)), u ∂ν) atTop (𝓝 0))
    (hK : ∀ n, KellyCampbell (μ n) (X n) ν σ (rate n) (T n))
    (hI : ∀ᶠ n in atTop, ∀ j < J n,
      stationIntensity (rate n) (T n) σ (ZwartDyadic.K (r n) (j+1)) ≤ C*4^j)
    (hcap : ∀ η > 0, ∃ M : ℕ → ℕ, ∃ c > 0, ∀ᶠ n in atTop,
      (M n : ℝ) ≤ c*r n ∧ μ n {x | ¬ capped (X n x) (T n) (M n)} ≤ ENNReal.ofReal η)
    (hrinit : ∀ L : ℕ, Tendsto (fun n => μ n {x | ((X n x).post
      (ZwartDyadic.K (r n) L) 0).Nonempty}) atTop (𝓝 0))
    (hrarr : ∀ L : ℕ, Tendsto (fun n => μ n {x | ((X n x).eligible
      (ZwartDyadic.K (r n) L) (T n)).Nonempty}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ n {x | ∃ t ∈ Set.Icc 0 (T n),
      ε*(r n) < (X n x).bigMass (b n) t}) atTop (𝓝 0) := by
  apply actual_stationary_big_residual_limit μ X T r b ν J hC (hr.mono fun _ h => h.1) hInt
  intro κ hκ
  obtain ⟨M,c,hc,hM⟩ := hcap (κ/4) (by positivity)
  refine ⟨M,c,hc,hM.mono (fun _ h => h.1),?_⟩
  intro δ hδ L
  have hr₀ := rare_threshold_lim μ X (fun n => ZwartDyadic.K (r n) 0) T (hrinit 0) (hrarr 0)
  have hrL := rare_threshold_lim μ X (fun n => ZwartDyadic.K (r n) L) T (hrinit L) (hrarr L)
  have hpp : (0:ℝ≥0∞) < ENNReal.ofReal (κ/4) := by
    rw [ENNReal.ofReal_pos]; positivity
  filter_upwards [hr,hI,hM,ENNReal.tendsto_nhds_zero.1 hr₀ _ hpp,
    ENNReal.tendsto_nhds_zero.1 hrL _ hpp] with n hn hI' hM' hz hL'
  let k := ZwartDyadic.K (r n)
  let intensity (j : ℕ) := stationIntensity (rate n) (T n) σ (k (j+1))
  let m (j : ℕ) := 2*(M n:ℝ)*ν.real (Ioi (k (j+1)))+δ*(3/2)^j
  have hz' : μ n {x | ∃ t ∈ Set.Icc 0 (T n), ((X n x).post (r n) t).Nonempty} ≤
      ENNReal.ofReal (κ/4) := by simpa [ZwartDyadic.K] using hz
  have h := physical_dyadic_tail_bound (μ n) (X n) ν hν hn.2.1 hn.1 hδ hC
    (M n) L (J n) hn.2.2.2 hM'.2 hz' hL' ((hK n).cap_measurable _) intensity
    (fun j _ => mul_nonneg (mul_nonneg hn.2.2.1 hn.2.1) ENNReal.toReal_nonneg)
    (fun j hj => hI' j (Finset.mem_Ico.mp hj).2)
    (fun j _ => (hK n).post_measurable _) (fun j _ => (hK n).kelly_binomial_mgf _ _)
    m (fun _ => rfl) (fun j _ => (hK n).marked_count_measurable _ _ _)
    (fun j _ => (hK n).marked_campbell _ _ _)
  refine h.trans ?_
  have hbound : 0 ≤ (1+C)*(24/(Real.log (3/2)*δ)^4)*(64/81)^L*(1-(64/81:ℝ))⁻¹ := by
    positivity
  rw [← ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ κ/4) (by positivity : (0:ℝ) ≤ κ/4),
      ← ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ κ/4+κ/4) (by positivity : (0:ℝ) ≤ κ/4),
      ← ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ κ/4+κ/4+κ/4) hbound]
  exact ENNReal.ofReal_le_ofReal (by linarith)
end ZwartStationary
