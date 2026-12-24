import SKPankovTerminalMassNoAtom
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Identification of the actual terminal cavity-field law from a.s.
convergence and locally bounded preterminal densities converging away
from zero. The terminal density is proved by countable interval
determination, not assumed as an input. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace SKPankov
noncomputable section

theorem terminal_no_atom_from_local_density_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    (p : ℕ → ℝ → ℝ)
    (hLaw : ∀ n, P.map (Xn n) = (volume : Measure ℝ).withDensity
      (fun z => ENNReal.ofReal (p n z)))
    (hBound : ∀ a b : ℝ, ∃ B : ℝ, 0≤B ∧ ∀ n z, z ∈ Icc a b → p n z ≤ B) (z : ℝ) :
    (P.map X) {z} = 0 := by
  obtain ⟨B,hB,hBound⟩ := hBound (z-1) (z+1)
  have hWin (r : ℝ) (hr : 0<r) (hr₁ : r<1) :
      (P.map X) (Ioo (z-r) (z+r)) ≤ ENNReal.ofReal (2*B*r) := by
    rw [Measure.map_apply hX measurableSet_Ioo]
    apply ae_limit_open_event_le_of_eventually_uniform_bound P Xn X hlim _ isOpen_Ioo _
    filter_upwards [] with n
    rw [← Measure.map_apply (hXn n) measurableSet_Ioo,hLaw,withDensity_apply _ measurableSet_Ioo]
    have hle : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioo (z-r) (z+r))),
        ENNReal.ofReal (p n u) ≤ ENNReal.ofReal B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hmem : u ∈ Icc (z-1) (z+1) := by
        exact ⟨by linarith only [hu.1,hr₁],by linarith only [hu.2,hr₁]⟩
      exact ENNReal.ofReal_le_ofReal (hBound n u hmem)
    calc
      _ ≤ ∫⁻ u in Ioo (z-r) (z+r), ENNReal.ofReal B ∂volume := lintegral_mono_ae hle
      _ = _ := by
        rw [setLIntegral_const,Real.volume_Ioo,← ENNReal.ofReal_mul hB]
        congr 1
        ring
  have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (2*B*r)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2*B*r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => ENNReal.ofReal (2*B*r))
        (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (2*B*(0:ℝ)))) :=
      hcont.continuousAt.continuousWithinAt.tendsto
    simpa using h
  haveI : NeBot (𝓝[>] (0:ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  have hEv : ∀ᶠ r : ℝ in 𝓝[>] 0, (P.map X) {z} ≤ ENNReal.ofReal (2*B*r) := by
    have hp : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0<r := self_mem_nhdsWithin
    have hlt : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r<1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hp,hlt] with r hr hr₁
    exact (measure_mono (show ({z} : Set ℝ) ⊆ Ioo (z-r) (z+r) from by
      intro u hu
      rw [mem_singleton_iff] at hu
      subst u
      exact ⟨by linarith only [hr],by linarith only [hr]⟩)).trans (hWin r hr hr₁)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto ht hEv)

/-- The actual a.s. limit law is absolutely continuous, with density p₁,
if the preterminal spatial densities are locally uniformly bounded and
converge pointwise outside zero. No assumed p₁ measurability is needed. -/
theorem terminal_actual_law_from_density_convergence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    (p : ℕ → ℝ → ℝ) (p₁ : ℝ → ℝ) (hpm : ∀ n, Measurable (p n))
    (hLaw : ∀ n, P.map (Xn n) = (volume : Measure ℝ).withDensity
      (fun z => ENNReal.ofReal (p n z)))
    (hBound : ∀ a b : ℝ, ∃ B : ℝ, 0≤B ∧ ∀ n z, z ∈ Icc a b → p n z ≤ B)
    (hpLim : ∀ z, z≠0 → Tendsto (fun n => p n z) atTop (𝓝 (p₁ z))) :
    P.map X = (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (p₁ z)) := by
  have hAtom : ∀ z, (P.map X) {z} = 0 :=
    terminal_no_atom_from_local_density_bound P Xn X hXn hX hlim p hLaw hBound
  letI : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  apply Measure.ext_of_Ioc
  intro a b hab
  let S := Ioc a b
  have hS : MeasurableSet S := measurableSet_Ioc
  have ha : ∀ᵐ ω ∂P, X ω ≠ a := by
    rw [ae_iff]
    have hh := hAtom a
    rw [Measure.map_apply hX (MeasurableSet.singleton a)] at hh
    simpa only [not_not,preimage,mem_singleton_iff] using hh
  have hb : ∀ᵐ ω ∂P, X ω ≠ b := by
    rw [ae_iff]
    have hh := hAtom b
    rw [Measure.map_apply hX (MeasurableSet.singleton b)] at hh
    simpa only [not_not,preimage,mem_singleton_iff] using hh
  let A (n : ℕ) := Xn n ⁻¹' S
  let A₁ := X ⁻¹' S
  let f (n : ℕ) := (A n).indicator (fun _ : Ω => (1:ℝ≥0∞))
  let f₁ := A₁.indicator (fun _ : Ω => (1:ℝ≥0∞))
  have hlimF : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (f₁ ω)) := by
    filter_upwards [hlim,ha,hb] with ω hw hna hnb
    apply tendsto_const_nhds.congr'
    by_cases hIn : X ω ∈ S
    · have hopen : X ω ∈ Ioo a b := ⟨hIn.1,lt_of_le_of_ne hIn.2 hnb⟩
      filter_upwards [hw.eventually (isOpen_Ioo.mem_nhds hopen)] with n hn
      simp only [f,f₁,A,A₁,indicator_of_mem (show ω ∈ X ⁻¹' S from hIn),
        indicator_of_mem (show ω ∈ Xn n ⁻¹' S from ⟨hn.1,hn.2.le⟩)]
    · have hOut : X ω < a ∨ b < X ω := by
        by_contra h
        push_neg at h
        exact hIn ⟨lt_of_le_of_ne h.1 (Ne.symm hna),h.2⟩
      rcases hOut with hleft|hright
      · filter_upwards [hw.eventually (Iio_mem_nhds hleft)] with n hn
        have hnot : ω ∉ Xn n ⁻¹' S := fun h => (not_lt_of_ge h.1.le) hn
        simp only [f,f₁,A,A₁,indicator_of_notMem (show ω ∉ X ⁻¹' S from hIn),
          indicator_of_notMem hnot]
      · filter_upwards [hw.eventually (Ioi_mem_nhds hright)] with n hn
        have hnot : ω ∉ Xn n ⁻¹' S := fun h => (not_lt_of_ge h.2) hn
        simp only [f,f₁,A,A₁,indicator_of_notMem (show ω ∉ X ⁻¹' S from hIn),
          indicator_of_notMem hnot]
  have htP := tendsto_lintegral_of_dominated_convergence (μ:=P)
    (F:=f) (f:=f₁) (fun _ => (1:ℝ≥0∞))
    (fun n => measurable_const.indicator ((hXn n) hS))
    (fun n => Filter.Eventually.of_forall fun ω => by
      by_cases h : ω∈A n <;> simp [f,h])
    (by simp) hlimF
  have hEq (n : ℕ) : (∫⁻ ω, f n ω ∂P) = (P.map (Xn n)) S := by
    rw [Measure.map_apply (hXn n) hS]
    simp [f,A,lintegral_indicator ((hXn n) hS)]
  have hEq₁ : (∫⁻ ω, f₁ ω ∂P) = (P.map X) S := by
    rw [Measure.map_apply hX hS]
    simp [f₁,A₁,lintegral_indicator (hX hS)]
  simp only [hEq,hEq₁] at htP
  obtain ⟨B,hB,hLoc⟩ := hBound a b
  have hpAE : ∀ᵐ z ∂((volume : Measure ℝ).restrict S),
      Tendsto (fun n => ENNReal.ofReal (p n z)) atTop (𝓝 (ENNReal.ofReal (p₁ z))) := by
    have hNe : ∀ᵐ z ∂(volume : Measure ℝ), z≠0 := by rw [ae_iff]; simp
    filter_upwards [ae_mono Measure.restrict_le_self hNe] with z hz
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpLim z hz)
  have htD := tendsto_lintegral_of_dominated_convergence
    (μ:=(volume : Measure ℝ).restrict S)
    (F:=fun n z => ENNReal.ofReal (p n z)) (f:=fun z => ENNReal.ofReal (p₁ z))
    (fun _ => ENNReal.ofReal B)
    (fun n => ENNReal.continuous_ofReal.measurable.comp (hpm n))
    (fun n => by
      filter_upwards [ae_restrict_mem hS] with z hz
      exact ENNReal.ofReal_le_ofReal (hLoc n z ⟨hz.1.le,hz.2⟩))
    (by rw [lintegral_const,Measure.restrict_apply_univ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [S]))
    hpAE
  have hEqD (n : ℕ) : (∫⁻ z in S, ENNReal.ofReal (p n z) ∂volume) =
      (P.map (Xn n)) S := by rw [hLaw,withDensity_apply _ hS]
  have hEqD₁ : (∫⁻ z in S, ENNReal.ofReal (p₁ z) ∂volume) =
      ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (p₁ z))) S := by
    rw [withDensity_apply _ hS]
  simp only [hEqD,hEqD₁] at htD
  exact tendsto_nhds_unique htP htD

#print axioms terminal_no_atom_from_local_density_bound
#print axioms terminal_actual_law_from_density_convergence

end
end SKPankov
