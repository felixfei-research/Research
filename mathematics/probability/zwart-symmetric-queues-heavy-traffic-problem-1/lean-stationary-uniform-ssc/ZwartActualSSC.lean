import ZwartActualStationaryTail
open Finset Set MeasureTheory Filter Topology
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

structure GridControls (X : Ω → Trace I) (G : Finset ℝ)
    (T T' ω A : ℝ) (control : Ω → Prop) : Prop where
  cover : ∀ t ∈ Set.Icc 0 T, ∃ s ∈ G, ∃ u ∈ G,
    s ∈ Set.Icc 0 T' ∧ u ∈ Set.Icc 0 T' ∧ s ≤ t ∧ t ≤ u
  modulus_arrival : ∀ x, control x → ∀ s ∈ G, ∀ u ∈ G,
    ∀ t ∈ Set.Icc 0 T, s ≤ t → t ≤ u →
    |(X x).workload t - (X x).workload s| ≤ ω ∧
    |(X x).workload t - (X x).workload u| ≤ ω ∧
    (((X x).arrivals s u).card : ℝ) ≤ A

theorem uniform_SSC_from_stationary_tail
    (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (T T' r b er : ℕ → ℝ)
    {e : ℝ} (he : 0 < e)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ 0 ≤ b n ∧ er n ≤ e)
    (hmean : Tendsto er atTop (𝓝 e))
    (hbig : ∀ ε > 0, Tendsto (fun n => μ n {x | ∃ t ∈ Set.Icc 0 (T' n),
      ε*r n < (X n x).bigMass (b n) t}) atTop (𝓝 0))
    (htight : ∀ η > 0, ∃ M : ℕ → ℕ, ∃ c > 0, ∀ᶠ n in atTop,
      (M n : ℝ) ≤ c*r n ∧ μ n {x | ¬ capped (X n x) (T' n) (M n)} ≤ ENNReal.ofReal η)
    (hgrid : ∀ δ > 0, ∃ G : ℕ → Finset ℝ, ∃ good : ℕ → Ω → Prop,
      (∀ᶠ n in atTop, GridControls (X n) (G n) (T n) (T' n) (δ*r n) (δ*r n) (good n)) ∧
      Tendsto (fun n => μ n {x | ¬ good n x}) atTop (𝓝 0) ∧
      ∀ M : ℕ → ℕ, ∀ c > 0, (∀ᶠ n in atTop, (M n:ℝ) ≤ c*r n) →
        ∀ α > 0, ∃ p : ℕ → ℝ≥0∞,
          (∀ᶠ n in atTop, ∀ g ∈ G n,
            μ n {x | capped (X n x) (T' n) (M n) ∧ α*r n <
              |(X n x).truncMass (b n) g-er n*(((X n x).active g).card:ℝ)|} ≤ p n) ∧
          Tendsto (fun n => ((G n).card : ℝ≥0∞)*p n) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ n {x | ∃ t ∈ Set.Icc 0 (T n),
      ε*r n < |(X n x).workload t - e*(((X n x).active t).card:ℝ)|}) atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_probability_zero
  intro η hη
  let δ := ε/(8*(e+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ + e*δ = ε/8 := by dsimp [δ]; field_simp; ring
  obtain ⟨G, good, hG, hg, htail⟩ := hgrid δ hδ
  obtain ⟨M,c,hc,hM⟩ := htight (η/4) (by positivity)
  obtain ⟨p,hp,hpn⟩ := htail M c hc (hM.mono fun _ h => h.1) (ε/8) (by positivity)
  have hpn' := ENNReal.tendsto_nhds_zero.1 hpn (ENNReal.ofReal (η/4))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hhg := ENNReal.tendsto_nhds_zero.1 hg (ENNReal.ofReal (η/4))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hbig' := ENNReal.tendsto_nhds_zero.1
    (hbig (ε/8) (by positivity)) (ENNReal.ofReal (η/4)) (ENNReal.ofReal_pos.2 (by positivity))
  have hm : ∀ᶠ n in atTop, e-er n < ε/(8*c) := by
    have hh : Tendsto (fun n => e-er n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := e)).sub hmean
    exact (tendsto_order.1 hh).2 _ (by positivity)
  filter_upwards [hr,hG,hM,hp,hpn',hhg,hbig',hm] with n hn hG' hM' hp' hpn'' hhg' hbig'' hm'
  have hbnd : (e-er n)*(M n:ℝ) ≤ ε/8*r n := by
    have h' := mul_le_mul_of_nonneg_right hm'.le (show 0 ≤ (M n:ℝ) by positivity)
    have h'' := mul_le_mul_of_nonneg_left hM'.1 (show 0 ≤ ε/(8*c) by positivity)
    have hcq : ε/(8*c)*(c*r n) = ε/8*r n := by field_simp
    rw [hcq] at h''
    exact h'.trans h''
  have hbud : ε/8*r n + ε/8*r n + (e-er n)*(M n:ℝ) + δ*r n + e*(δ*r n) ≤ ε*r n := by
    have hp : δ*r n + e*(δ*r n) = ε/8*r n := by calc
      _ = (δ+e*δ)*r n := by ring
      _ = _ := by rw [hδε]
    nlinarith only [hbnd, hp, mul_nonneg hε.le hn.1.le]
  have hh := stationary_continuous_time_bound (μ n) (X n) (M n) (G n)
    he.le hn.2.1 hn.2.2 hG'.cover (good n) hG'.modulus_arrival hM'.2 hbig'' hp' hhg'
  exact ((measure_mono (show {x | ∃ t ∈ Set.Icc 0 (T n), ε*r n<
    |(X n x).workload t-e*(((X n x).active t).card:ℝ)|} ⊆ _ by
      rintro x ⟨t,ht,h⟩
      exact ⟨t,ht,hbud.trans_lt h⟩)).trans hh).trans <| by
    rw [show ENNReal.ofReal η =
        ENNReal.ofReal (η/4)+ENNReal.ofReal (η/4)+ENNReal.ofReal (η/4)+ENNReal.ofReal (η/4) by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring]
    exact add_le_add (add_le_add_left hpn'' _) le_rfl
end ZwartStationary
