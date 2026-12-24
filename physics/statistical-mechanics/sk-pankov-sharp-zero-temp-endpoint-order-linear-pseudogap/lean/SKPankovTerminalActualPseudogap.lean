import SKPankovTerminalLinearProfile

/-! The terminal small-field order and exact terminal cavity density:
a combined endpoint as a consequence of the actual inverse-flow limit
and verified preterminal wedge. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace SKPankov
noncomputable section

/-- Integration of the linear lower profile gives an actual positive
quadratic small-field mass, with no differentiability at zero required. -/
theorem terminal_small_field_mass_lower
    (p₁ : ℝ → ℝ) (c δ a : ℝ) (hc : 0<c) (ha : 0<a) (had : a<δ)
    (hLo : ∀ z, |z|<δ → c*|z|≤p₁ z) :
    ENNReal.ofReal (c*a^2/4) ≤
      ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (p₁ z))) (Ioo (-a) a) := by
  let J := Ioo (a/2) a
  let μ := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (p₁ z))
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hSub : J⊆Ioo (-a) a := by
    intro z hz
    exact ⟨by linarith only [hz.1,ha],hz.2⟩
  have hBound : ∀ᵐ z ∂((volume : Measure ℝ).restrict J),
      ENNReal.ofReal (c*a/2) ≤ ENNReal.ofReal (p₁ z) := by
    filter_upwards [ae_restrict_mem hJ] with z hz
    have hz₀ : 0<z := by linarith only [ha,hz.1]
    have hzδ : |z|<δ := by rw [abs_of_pos hz₀]; exact hz.2.trans had
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = c*(a/2) := by ring
      _ ≤ c*|z| := by rw [abs_of_pos hz₀]; exact mul_le_mul_of_nonneg_left hz.1.le hc.le
      _ ≤ p₁ z := hLo z hzδ
  calc
    _ = ∫⁻ z in J, ENNReal.ofReal (c*a/2) ∂volume := by
      rw [setLIntegral_const,Real.volume_Ioo,← ENNReal.ofReal_mul (by positivity : 0≤c*a/2)]
      congr 1
      ring
    _ ≤ ∫⁻ z in J, ENNReal.ofReal (p₁ z) ∂volume := lintegral_mono_ae hBound
    _ = μ J := by rw [withDensity_apply _ hJ]
    _ ≤ μ (Ioo (-a) a) := measure_mono hSub

/-- All terminal density and small-field conclusions in the manuscript,
once the actual inverse-flow densities converge locally uniformly away
from zero and the actual preterminal wedge is available. The density of
the terminal random variable is a conclusion, not a hypothesis. -/
theorem actual_terminal_cavity_pseudogap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    (p : ℕ → ℝ → ℝ) (p₁ : ℝ → ℝ) (s : ℕ → ℝ)
    (hp : ∀ n, Continuous (p n)) (hpNN : ∀ n z, 0≤p n z)
    (hEven : ∀ n z, p n (-z)=p n z) (h₀ : p₁ 0=0)
    (hs : Tendsto s atTop (𝓝 0))
    (c C δ : ℝ) (hc : 0<c) (hC : 0<C) (hδ : 0<δ)
    (hLaw : ∀ n, P.map (Xn n) = (volume : Measure ℝ).withDensity
      (fun z => ENNReal.ofReal (p n z)))
    (hW : ∀ᶠ n in atTop, ∀ z, |z|<δ →
      c*(s n+|z|) ≤ p n z ∧ p n z ≤ C*(s n+|z|))
    (hUnif : TendstoLocallyUniformlyOn p p₁ atTop ({0}ᶜ : Set ℝ)) :
    (P.map X = (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (p₁ z))) ∧
      Continuous p₁ ∧ (∀ z, 0≤p₁ z) ∧ (∀ z, p₁ (-z)=p₁ z) ∧ p₁ 0=0 ∧
      (∀ z, |z|<δ → c*|z|≤p₁ z ∧ p₁ z≤C*|z|) ∧
      (P.map X) {0}=0 ∧
      (∀ a, 0<a → a<δ → ENNReal.ofReal (c*a^2/4) ≤ (P.map X) (Ioo (-a) a) ∧
        (P.map X) (Ioo (-a) a) ≤ ENNReal.ofReal (4*C*a^2)) := by
  obtain ⟨hcont,hNN,hEv,hwedge,hcompact⟩ :=
    terminal_linear_profile_and_compact_uniform_convergence p p₁ s hp hpNN hEven h₀ hs c C δ hc hC hδ hW hUnif
  have hBound := terminal_locally_bounded_sequence p p₁ hp hcont hcompact
  have hLimit (z : ℝ) (hz : z≠0) : Tendsto (fun n => p n z) atTop (𝓝 (p₁ z)) :=
    hUnif.tendsto_at (by simpa)
  have hTerminal := terminal_actual_law_from_density_convergence P Xn X hXn hX hlim
    p p₁ (fun n => (hp n).measurable) hLaw hBound hLimit
  obtain ⟨hUpper,hAtom⟩ := terminal_small_field_upper_and_no_atom P Xn X hXn hX hlim
    p s hs C δ hC.le hδ hLaw (hW.mono fun n hn z hz => (hn z hz).2)
  refine ⟨hTerminal,hcont,hNN,hEv,h₀,hwedge,hAtom,?_⟩
  intro a ha had
  refine ⟨?_,hUpper a ha had⟩
  rw [hTerminal]
  exact terminal_small_field_mass_lower p₁ c δ a hc ha had (fun z hz => (hwedge z hz).1)

#print axioms terminal_small_field_mass_lower
#print axioms actual_terminal_cavity_pseudogap

end
end SKPankov
