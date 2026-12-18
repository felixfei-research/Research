import ZwartRareMoment
open Set MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

theorem physical_residual_tail
    (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (T r b rate : ℕ → ℝ)
    (ν σ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : Integrable id ν) (hσ : Integrable (fun y : ℝ => y^2) σ)
    {V Q : ℝ} (hV : 0 ≤ V) (hQ : 0 ≤ Q)
    (hr : Tendsto r atTop atTop) (hb : Tendsto b atTop atTop)
    (hrate : ∀ᶠ n in atTop, 0 ≤ rate n ∧ 0 ≤ T n ∧ rate n*T n ≤ V*(r n)^2 ∧ b n < r n)
    (hK : ∀ n, KellyCampbell (μ n) (X n) ν σ (rate n) (T n))
    (hcap : ∀ η > 0, ∃ M : ℕ → ℕ, ∃ c > 0, ∀ᶠ n in atTop,
      (M n : ℝ) ≤ c*r n ∧ μ n {x | ¬ capped (X n x) (T n) (M n)} ≤ ENNReal.ofReal η)
    (hinit_union : ∀ᶠ n in atTop, ∀ K > 0, μ n {x | ((X n x).post K 0).Nonempty} ≤
      ENNReal.ofReal (Q*r n*ν.real (Ioi K)))
    (hmarked_union : ∀ᶠ n in atTop, ∀ K > 0, μ n {x | ((X n x).eligible K (T n)).Nonempty} ≤
      ENNReal.ofReal (stationIntensity (rate n) (T n) σ K)) :
    ∀ ε > 0, Tendsto (fun n => μ n {x | ∃ t ∈ Set.Icc 0 (T n),
      ε*r n < (X n x).bigMass (b n) t}) atTop (𝓝 0) := by
  let J (n : ℕ) := first_dyadic_below (r n) (b n)
  have hpos : ∀ᶠ n in atTop, 0 < r n ∧ 0 < b n :=
    (hr.eventually (eventually_gt_atTop 0)).and (hb.eventually (eventually_gt_atTop 0))
  have hspec : ∀ᶠ n in atTop, b n/2 < ZwartDyadic.K (r n) (J n) ∧
      ZwartDyadic.K (r n) (J n) ≤ b n := by
    filter_upwards [hpos,hrate] with n hn hk
    exact first_dyadic_below_spec hn.1 hn.2 hk.2.2.2
  have hb₂ : Tendsto (fun n => b n/2) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2⁻¹) hb
  have hthr : Tendsto (fun n => ZwartDyadic.K (r n) (J n)) atTop atTop :=
    tendsto_atTop_mono' _ (hspec.mono fun _ h => h.1.le) hb₂
  let C := 4*V*(∫ y : ℝ, y^2 ∂σ)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg x)
  refine stationary_tail_from_kelly_campbell μ X T r b rate ν σ hν J hC ?_ ?_
    hK ?_ hcap ?_ ?_
  · filter_upwards [hpos,hrate,hspec] with n hn hs hu
    exact ⟨hn.1,hs.2.1,hs.1,hu.2⟩
  · simpa [id] using moment_tail_vanishes ν id hν _ hthr
  · filter_upwards [hpos,hrate] with n hn hh
    intro j _
    exact supplement_intensity_envelope σ hσ hn.1 hh.1 hh.2.1 hh.2.2.1 j
  · intro L
    let c : ℝ := (1/2)^L
    have hc : 0 < c := by dsimp [c]; positivity
    have hq := stationary_residual_first_moment ν hν r hr hc hQ
    have hQ' : Tendsto (fun n => ENNReal.ofReal (Q*r n*ν.real (Ioi (c*r n)))) atTop (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ'
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hpos,hinit_union] with n hn hh
    simpa [c, ZwartDyadic.K, mul_comm (r n)] using hh (c*r n) (mul_pos hc hn.1)
  · intro L
    let c : ℝ := (1/2)^L
    have hc : 0 < c := by dsimp [c]; positivity
    have hq := fixed_threshold_intensity_goes_zero σ r rate T V c hc hσ
      (by filter_upwards [hpos,hrate] with n hn hh; exact ⟨hn.1,hh.1,hh.2.1,hh.2.2.1⟩)
      (moment_tail_vanishes σ _ hσ _ (Tendsto.const_mul_atTop hc hr))
    have hQ' : Tendsto (fun n => ENNReal.ofReal (stationIntensity (rate n) (T n) σ (c*r n)))
        atTop (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ'
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hpos,hmarked_union] with n hn hh
    simpa [c, ZwartDyadic.K, mul_comm (r n)] using hh (c*r n) (mul_pos hc hn.1)

end ZwartStationary
