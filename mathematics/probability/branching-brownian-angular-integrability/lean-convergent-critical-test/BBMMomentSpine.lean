import BBMDaughterMoment
import BBMWeightedEndpoint
open Set MeasureTheory Filter
open scoped ENNReal NNReal
namespace BBMConvergent

theorem KilledTree.leafPower_nonneg (T : KilledTree) (p : ℝ) : 0≤T.leafPower p := by
  induction T with
  | leaf w => exact Real.rpow_nonneg w.2 _
  | branch l r hl hr => exact add_nonneg hl hr

theorem KilledTree.branchPower_nonneg (T : KilledTree) {p : ℝ} (hp : 1≤p) :
    0≤T.branchPowerIncrement p := by
  induction T with
  | leaf => exact le_rfl
  | branch l r hl hr => exact add_nonneg (add_nonneg hl hr) (increment_nonneg hp l.mass_nonneg r.mass_nonneg)

noncomputable def tilt (g : ℝ→ℝ) (s z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(g s-z)))

noncomputable def weightedLeaf (g : ℝ→ℝ) (H : ℝ→ℝ→ℝ) (s z : ℝ) : ℝ :=
  Real.exp (g s-z)*H s z

theorem tilted_power_bound {g : ℝ→ℝ} {H : ℝ→ℝ→ℝ}
    {p C s z : ℝ} (hp : 1≤p) (hp2 : p≤2) (hC : 1≤C) (hz : 0≤z)
    (hH0 : 0≤H s z) (hH : H s z≤C*(1+z)) :
    tilt g s z*ENNReal.ofReal ((weightedLeaf g H s z)^p) ≤
      ENNReal.ofReal (C^2)*spineWeight g (p-1) p s z := by
  have hC0 : 0≤C := by linarith
  unfold tilt weightedLeaf spineWeight gapWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (Real.exp_pos _).le hH0,← Real.exp_mul,← mul_assoc,← Real.exp_add,
    show -(g s-z)+(g s-z)*p=(p-1)*g s+(-(p-1)*z) by ring,Real.exp_add]
  have ht := Real.rpow_le_rpow hH0 hH (by linarith : 0≤p)
  rw [Real.mul_rpow hC0 (by linarith)] at ht
  have hC2 := Real.rpow_le_rpow_of_exponent_le hC hp2
  have hh := ht.trans (mul_le_mul_of_nonneg_right (hC2.trans_eq (Real.rpow_natCast C 2))
    (Real.rpow_nonneg (by linarith) _))
  nlinarith only [mul_le_mul_of_nonneg_left hh
    (show 0≤Real.exp ((p-1)*g s)*Real.exp (-(p-1)*z) by positivity)]

structure FiniteSpineHorizon {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (tree : Ω→KilledTree) (T : ℝ)
    (g : ℝ→ℝ) (H : ℝ→ℝ→ℝ) (spine : ℝ→Measure ℝ) where
  daughters : ℝ→ℝ→Measure ℝ≥0
  daughterProb : ∀ s z, IsProbabilityMeasure (daughters s z)
  daughterMeanFinite : ∀ s z, Integrable (fun r : ℝ≥0 => (r:ℝ)) (daughters s z)
  daughterMean : ∀ s z, (∫ r : ℝ≥0,(r:ℝ) ∂daughters s z) = weightedLeaf g H s z
  measurableLeaf : ∀ p, Measurable (fun ω => ENNReal.ofReal ((tree ω).leafPower p))
  measurableBranch : ∀ p, Measurable (fun ω => ENNReal.ofReal ((tree ω).branchPowerIncrement p))
  gapPos : ∀ s, ∀ᵐ z ∂spine s, 0≤z
  leafSpine : ∀ p, (∫⁻ ω,ENNReal.ofReal ((tree ω).leafPower p) ∂P) =
    ∫⁻ z, tilt g T z * ENNReal.ofReal ((weightedLeaf g H T z)^p) ∂spine T
  branchSpine : ∀ p, (∫⁻ ω,ENNReal.ofReal ((tree ω).branchPowerIncrement p) ∂P) =
    ∫⁻ s in Ioc 0 T, ∫⁻ z, tilt g s z *
      (∫⁻ d : ℝ≥0×ℝ≥0, ENNReal.ofReal (increment p d.1 d.2)
        ∂(daughters s z).prod (daughters s z)) ∂spine s

theorem actual_finite_killed_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {tree : Ω→KilledTree} {T : ℝ} {g H spine} (D : FiniteSpineHorizon P tree T g H spine)
    {p C : ℝ} (hp : 1≤p) (hp2 : p≤2) (hC : 1≤C)
    (hH : ∀ s z, 0≤z → 0≤H s z ∧ H s z≤C*(1+z)) :
    (∫⁻ ω, ENNReal.ofReal ((tree ω).mass^p) ∂P) ≤
      ENNReal.ofReal (C^2)* (∫⁻ z, spineWeight g (p-1) p T z ∂spine T) +
        8*ENNReal.ofReal (C^2)*(∫⁻ s in Ioc 0 T,∫⁻ z,spineWeight g (p-1) p s z ∂spine s) := by
  have hW (s : ℝ) : Measurable (spineWeight g (p-1) p s) := by
    unfold spineWeight gapWeight; fun_prop
  simp_rw [KilledTree.actual_power_split,ENNReal.ofReal_add (KilledTree.leafPower_nonneg _ _)
    (KilledTree.branchPower_nonneg _ hp)]
  rw [lintegral_add_left (D.measurableLeaf _),D.leafSpine,D.branchSpine]
  apply add_le_add
  · rw [← lintegral_const_mul _ (hW T)]
    apply lintegral_mono_ae
    filter_upwards [D.gapPos T] with z hz
    exact tilted_power_bound hp hp2 hC hz (hH T z hz).1 (hH T z hz).2
  · rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    apply lintegral_mono
    intro s
    dsimp only
    rw [← lintegral_const_mul _ (hW s)]
    apply lintegral_mono_ae
    filter_upwards [D.gapPos s] with z hz
    letI := D.daughterProb s z
    have hn : 0≤weightedLeaf g H s z := mul_nonneg (Real.exp_pos _).le (hH s z hz).1
    have hD := independent_daughter_increment (D.daughters s z) hp hp2 hn (D.daughterMeanFinite s z)
      (D.daughterMean s z).le
    have h1 := mul_le_mul_left' hD (tilt g s z)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_ofNat] at h1
    refine h1.trans ?_
    rw [← mul_left_comm]
    simpa only [mul_assoc] using mul_le_mul_left' (tilted_power_bound (g := g) hp hp2 hC hz (hH s z hz).1 (hH s z hz).2) (8 : ℝ≥0∞)

end BBMConvergent
