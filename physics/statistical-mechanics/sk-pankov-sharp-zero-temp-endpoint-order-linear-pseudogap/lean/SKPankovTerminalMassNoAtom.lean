import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Terminal small-field probability and absence of an atom directly from
almost-sure convergence of the actual cavity field and the preterminal
density envelope. No assumed terminal density or open-set convergence. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace SKPankov
noncomputable section

theorem ae_limit_open_event_le_of_eventually_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    (U : Set ℝ) (hU : IsOpen U) (B : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, P (Xn n ⁻¹' U) ≤ B) :
    P (X ⁻¹' U) ≤ B := by
  let T (m : ℕ) : Set Ω := {ω | ∀ n ≥ m, Xn n ω ∈ U}
  have hmono : Monotone T := by
    intro a b hab ω hω n hn
    exact hω n (hab.trans hn)
  have hsub : (X ⁻¹' U) ≤ᵐ[P] ⋃ m, T m := by
    filter_upwards [hlim] with ω hw hω
    have hE : ∀ᶠ n in atTop, Xn n ω ∈ U := hw.eventually (hU.mem_nhds hω)
    obtain ⟨m,hm⟩ := eventually_atTop.1 hE
    exact mem_iUnion.2 ⟨m,hm⟩
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 hbound
  have hTB (m : ℕ) : P (T m) ≤ B := by
    have hT : T m ⊆ Xn (max m m₀) ⁻¹' U :=
      fun _ hω => hω (max m m₀) (le_max_left _ _)
    exact (measure_mono hT).trans (hm₀ _ (le_max_right _ _))
  calc
    _ ≤ P (⋃ m, T m) := measure_mono_ae hsub
    _ = ⨆ m, P (T m) := hmono.measure_iUnion
    _ ≤ B := iSup_le hTB

/-- Actual density envelope integrates to a quadratic small-window mass at
each preterminal strip with √τ≤a. This uses the literal pushforward law. -/
theorem preterminal_small_field_mass_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (hX : Measurable X) (p : ℝ → ℝ) (s a C : ℝ)
    (ha : 0<a) (hC : 0≤C) (hsa : s≤a)
    (hLaw : P.map X = (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (p z)))
    (hUpper : ∀ z ∈ Ioo (-a) a, p z ≤ C*(s+|z|)) :
    P (X ⁻¹' Ioo (-a) a) ≤ ENNReal.ofReal (4*C*a^2) := by
  rw [← Measure.map_apply hX measurableSet_Ioo,hLaw,withDensity_apply _ measurableSet_Ioo]
  have hle : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Ioo (-a) a)),
      ENNReal.ofReal (p z) ≤ ENNReal.ofReal (2*C*a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    apply ENNReal.ofReal_le_ofReal
    have hza : |z|≤a := abs_le.2 ⟨hz.1.le,hz.2.le⟩
    calc
      _ ≤ C*(s+|z|) := hUpper z hz
      _ ≤ 2*C*a := by
        have h : s+|z|≤2*a := by linarith only [hsa,hza]
        calc
          _ ≤ C*(2*a) := mul_le_mul_of_nonneg_left h hC
          _ = _ := by ring
  calc
    _ ≤ ∫⁻ z in Ioo (-a) a, ENNReal.ofReal (2*C*a) ∂volume := lintegral_mono_ae hle
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioo,← ENNReal.ofReal_mul (by positivity : 0≤2*C*a)]
      congr 1
      ring

/-- Actual a.s. terminal limit inherits the quadratic upper bound, and
the terminal law has no atom at the origin. No terminal density is assumed. -/
theorem terminal_small_field_upper_and_no_atom
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    (p : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (C δ : ℝ) (hC : 0≤C) (hδ : 0<δ)
    (hLaw : ∀ n, P.map (Xn n) = (volume : Measure ℝ).withDensity
      (fun z => ENNReal.ofReal (p n z)))
    (hUpper : ∀ᶠ n in atTop, ∀ z, |z|<δ → p n z ≤ C*(s n+|z|)) :
    (∀ a, 0<a → a<δ → (P.map X) (Ioo (-a) a) ≤ ENNReal.ofReal (4*C*a^2)) ∧
      (P.map X) {0} = 0 := by
  have hWin (a : ℝ) (ha : 0<a) (had : a<δ) :
      P (X ⁻¹' Ioo (-a) a) ≤ ENNReal.ofReal (4*C*a^2) := by
    apply ae_limit_open_event_le_of_eventually_uniform_bound P Xn X hlim _ isOpen_Ioo _
    filter_upwards [hUpper,hs.eventually (Iio_mem_nhds ha)] with n hUp hn
    apply preterminal_small_field_mass_upper P (Xn n) (hXn n) (p n) (s n) a C
      ha hC hn.le (hLaw n)
    intro z hz
    exact hUp z ((abs_lt.2 hz).trans had)
  have hWin' (a : ℝ) (ha : 0<a) (had : a<δ) :
      (P.map X) (Ioo (-a) a) ≤ ENNReal.ofReal (4*C*a^2) := by
    rw [Measure.map_apply hX measurableSet_Ioo]
    exact hWin a ha had
  refine ⟨hWin',?_⟩
  have hlim0 : Tendsto (fun a : ℝ => ENNReal.ofReal (4*C*a^2))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun a : ℝ => ENNReal.ofReal (4*C*a^2)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))
    have ht : Tendsto (fun a : ℝ => ENNReal.ofReal (4*C*a^2))
        (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (4*C*(0:ℝ)^2))) :=
      hcont.continuousAt.continuousWithinAt.tendsto
    simpa using ht
  haveI : NeBot (𝓝[>] (0:ℝ)) := nhdsGT_neBot_of_exists_gt ⟨δ,hδ⟩
  have hEv : ∀ᶠ a : ℝ in 𝓝[>] 0, (P.map X) {0} ≤ ENNReal.ofReal (4*C*a^2) := by
    have hp : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<a := self_mem_nhdsWithin
    have hlt : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a<δ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    filter_upwards [hp,hlt] with a ha had
    exact (measure_mono (show ({0} : Set ℝ) ⊆ Ioo (-a) a from by
      intro z hz
      rw [mem_singleton_iff] at hz
      subst z
      exact ⟨by linarith only [ha],ha⟩)).trans (hWin' a ha had)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto hlim0 hEv)

#print axioms ae_limit_open_event_le_of_eventually_uniform_bound
#print axioms preterminal_small_field_mass_upper
#print axioms terminal_small_field_upper_and_no_atom

end
end SKPankov
