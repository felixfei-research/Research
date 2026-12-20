import FermionicCompactness.PureComplexLimitConstraints
import FermionicCompactness.PurePotentialEnergyFatou

/-!
# The actual pure, complex, spinless whole-space energy closure

The lower-bound engine keeps the original density constraint, normalization,
sign, and kinetic constant. A joint subsequence of the finite Cartesian
energy components and the real energy limit yields a genuine limiting
wavefunction with no larger total cost. This is a one-sided result; there
is no density recovery, Dirichlet boundary or mixed-state claim.
-/
open MeasureTheory Set Filter Function
open scoped Topology BigOperators ContDiff
namespace FermionicCompactness
set_option maxHeartbeats 1200000

variable {d n : ℕ}

noncomputable def actualComplexKinetic
    (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) : ℝ :=
  ∑ p, ∫ X, Complex.normSq (q p X)

noncomputable def actualPureCost (V : PhysicalConfig d n → ℝ) (u : PhysicalConfig d n → ℂ)
    (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) : ℝ :=
  actualComplexKinetic q + ∫ X, V X*Complex.normSq (u X)

private theorem split_kinetic
    (q : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hqR : ∀ p, Integrable (fun X => (q p X).re^2) volume)
    (hqI : ∀ p, Integrable (fun X => (q p X).im^2) volume) :
    actualComplexKinetic q =
      (∑ p, ∫ X, (q p X).re^2)+(∑ p, ∫ X, (q p X).im^2) := by
  unfold actualComplexKinetic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← integral_add (hqR p) (hqI p)]
  refine integral_congr_ae (Eventually.of_forall (fun X => ?_))
  change Complex.normSq (q p X) = (q p X).re^2+(q p X).im^2
  simp only [Complex.normSq_apply,pow_two]

private theorem real_imag_sq_integrable
    (f : PhysicalConfig d n → ℂ) (hf : Measurable f)
    (hF : Integrable (fun X => Complex.normSq (f X)) volume) :
    Integrable (fun X => (f X).re^2) volume ∧ Integrable (fun X => (f X).im^2) volume := by
  constructor
  · refine hF.mono' ((Complex.continuous_re.measurable.comp hf).pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (f X)).1
  · refine hF.mono' ((Complex.continuous_im.measurable.comp hf).pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (f X)).2

/-- A sequence of actual normalized pure states with a convergent finite
cost has a genuine admissible limiting competitor at the limit density,
provided the density roots converge strongly in L². -/
theorem pure_complex_exact_density_energy_closed_at_finite_limit
    (V : PhysicalConfig d n → ℝ) (hVM : Measurable V) (hV : ∀ X, 0 ≤ V X)
    (u : ℕ → PhysicalConfig d n → ℂ) (hu : ∀ k, Measurable (u k))
    (hU : ∀ k, Integrable (complexConfigurationProbability (u k)) volume)
    (hNorm : ∀ k, (∫ X, complexConfigurationProbability (u k) X) = 1)
    (hAnti : ∀ k, complexSpinlessAntisymmetric (u k))
    (hPotential : ∀ k, Integrable (fun X => V X*Complex.normSq (u k X)) volume)
    (a : ℕ → PhysicalPoint d → ℝ) (a₀ : PhysicalPoint d → ℝ)
    (ha : ∀ k, Measurable (a k)) (ha₀ : Measurable a₀)
    (haI : ∀ k, Integrable (fun x => (a k x)^2) volume)
    (haI₀ : Integrable (fun x => (a₀ x)^2) volume)
    (hρ : ∀ k, actualComplexPhysicalDensity (u k) =ᵐ[volume] fun x => a k x^2)
    (haConv : Tendsto (fun k => ∫ x, (a k x-a₀ x)^2) atTop (𝓝 0))
    (q : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hq : ∀ k p, Measurable (q k p) ∧ Integrable (complexConfigurationProbability (q k p)) volume ∧
      complexPhysicalWeakDerivative p (u k) (q k p))
    (B K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ k, (∫ x, (a k x)^2) ≤ B)
    (hEnergy : ∀ k, actualComplexKinetic (q k) ≤ K)
    (L : ℝ) (hCost : Tendsto (fun k => actualPureCost V (u k) (q k)) atTop (𝓝 L)) :
    ∃ ψ : PhysicalConfig d n → ℂ, Measurable ψ ∧ Integrable (complexConfigurationProbability ψ) volume ∧
      (∫ X, complexConfigurationProbability ψ X) = 1 ∧ complexSpinlessAntisymmetric ψ ∧
      (actualComplexPhysicalDensity ψ =ᵐ[volume] fun x => (a₀ x)^2) ∧
      Integrable (fun X => V X*Complex.normSq (ψ X)) volume ∧
      ∃ g : PhysicalAxis d n → PhysicalConfig d n → ℂ,
        (∀ p, Measurable (g p) ∧ Integrable (complexConfigurationProbability (g p)) volume ∧
          complexPhysicalWeakDerivative p ψ (g p)) ∧
        actualPureCost V ψ g ≤ L := by
  obtain ⟨ψ,hψM,hψI,φ,hφ,hC⟩ :=
    complex_pure_strong_subsequence_from_density_roots_and_actual_kinetic
      u hu hU hAnti a a₀ ha ha₀ haI haI₀ hρ haConv q hq 1 K hK (fun k => (hNorm k).le) hEnergy
  have hψL := actual_complex_power_memLp ψ hψM hψI
  have hUφL (k : ℕ) := actual_complex_power_memLp (u (φ k)) (hu (φ k)) (hU (φ k))
  have hψNorm : (∫ X, complexConfigurationProbability ψ X) = 1 := by
    change (∫ X, Complex.normSq (ψ X)) = 1
    simp only [Complex.normSq_eq_norm_sq]
    exact actual_L2_limit_preserves_mass (u ∘ φ) ψ hUφL hψL
      (by simpa only [Function.comp_apply,Complex.normSq_eq_norm_sq] using hC) 1
      (fun k => by
        have hN := hNorm (φ k)
        change (∫ X, Complex.normSq (u (φ k) X)) = 1 at hN
        simpa only [Function.comp_apply,Complex.normSq_eq_norm_sq] using hN)
  have hψρ := literal_density_of_strong_complex_and_root_limits
    (u ∘ φ) ψ (fun k => hu (φ k)) hψM (fun k => hU (φ k)) hψI hC
    (a ∘ φ) a₀ (fun k => ha (φ k)) ha₀ (fun k => haI (φ k)) haI₀ (haConv.comp hφ.tendsto_atTop)
    (fun k => hρ (φ k)) 1 B (fun k => (hNorm (φ k)).le) (fun k => hB (φ k))
  obtain ⟨θ,hθ,hAE⟩ := actual_L2_limit_has_ae_subsequence (u ∘ φ) ψ hUφL hψL
    (by simpa only [Function.comp_apply,Complex.normSq_eq_norm_sq] using hC)
  let τ := φ ∘ θ
  have hψAnti := complex_spinless_sign_closed_under_ae_limit (u ∘ τ) ψ (fun k => hAnti (τ k)) hAE
  let E (k : ℕ) : Sum (PhysicalAxis d n) (PhysicalAxis d n) → ℝ :=
    Sum.elim (fun p => ∫ X, (q (τ k) p X).re^2) (fun p => ∫ X, (q (τ k) p X).im^2)
  have hE₀ (k : ℕ) (p : Sum (PhysicalAxis d n) (PhysicalAxis d n)) : 0 ≤ E k p := by
    cases p <;> exact integral_nonneg fun _ => sq_nonneg _
  have hSplit (k : ℕ) : (∑ p, E k p) = actualComplexKinetic (q (τ k)) := by
    simp only [E,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact (split_kinetic _
      (fun p => (real_imag_sq_integrable _ (hq (τ k) p).1 (hq (τ k) p).2.1).1)
      (fun p => (real_imag_sq_integrable _ (hq (τ k) p).1 (hq (τ k) p).2.1).2)).symm
  obtain ⟨E₀,ξ,hξ,hOwn,hSum⟩ := finite_coordinate_energies_converge_on_a_subsequence E K hE₀
    (fun k => (hSplit k).trans_le (hEnergy (τ k)))
  let γ := τ ∘ ξ
  have hγ : StrictMono γ := (hφ.comp hθ).comp hξ
  have hCFinal : Tendsto (fun k => ∫ X, Complex.normSq (u (γ k) X-ψ X)) atTop (𝓝 0) :=
    hC.comp (hθ.tendsto_atTop.comp hξ.tendsto_atTop)
  have hAEFinal : ∀ᵐ X ∂volume, Tendsto (fun k => u (γ k) X) atTop (𝓝 (ψ X)) :=
    hAE.mono (fun X hX => hX.comp hξ.tendsto_atTop)
  have hEnergyFinal : Tendsto (fun k => actualComplexKinetic (q (γ k))) atTop (𝓝 (∑ p, E₀ p)) :=
    hSum.congr (fun k => hSplit (ξ k))
  have hVLim : Tendsto (fun k => ∫ X, V X*Complex.normSq (u (γ k) X))
      atTop (𝓝 (L-(∑ p, E₀ p))) := by
    simpa only [Function.comp_apply,actualPureCost,add_sub_cancel_left] using
      (hCost.comp hγ.tendsto_atTop).sub hEnergyFinal
  obtain ⟨hψV,hVUpper⟩ := pure_potential_limit_of_actual_ae V hVM hV (u ∘ γ) ψ
    (fun k => hu (γ k)) hψM (fun k => hPotential (γ k)) hAEFinal _ hVLim
  have hErrI (k : ℕ) : Integrable (fun X => Complex.normSq (u (γ k) X-ψ X)) volume := by
    have hh := (actual_complex_power_memLp _ (hu (γ k)) (hU (γ k))).sub hψL
    simpa only [Complex.normSq_eq_norm_sq,Pi.sub_apply] using
      (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hRealConv : Tendsto (fun k => ∫ X, ((u (γ k) X).re-(ψ X).re)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hCFinal
    exact integral_mono
      (by simpa only [Complex.sub_re] using
        (real_imag_sq_integrable (fun X => u (γ k) X-ψ X) ((hu (γ k)).sub hψM) (hErrI k)).1)
      (hErrI k) (fun X => by simpa only [Complex.sub_re] using (component_squares_le_complexProbability (u (γ k) X-ψ X)).1)
  have hImagConv : Tendsto (fun k => ∫ X, ((u (γ k) X).im-(ψ X).im)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hCFinal
    exact integral_mono
      (by simpa only [Complex.sub_im] using
        (real_imag_sq_integrable (fun X => u (γ k) X-ψ X) ((hu (γ k)).sub hψM) (hErrI k)).2)
      (hErrI k) (fun X => by simpa only [Complex.sub_im] using (component_squares_le_complexProbability (u (γ k) X-ψ X)).2)
  have hReal (p : PhysicalAxis d n) := weak_derivative_of_L2_limit_and_coordinate_energy_limit
    (FermionicReservoir.latticeCoordinateDirection p.1 p.2)
    (fun k X => (u (γ k) X).re) (fun X => (ψ X).re)
    (fun k => (memLp_two_iff_integrable_sq ((Complex.continuous_re.measurable.comp (hu (γ k))).aestronglyMeasurable)).mpr
      (real_imag_sq_integrable _ (hu (γ k)) (hU (γ k))).1)
    ((memLp_two_iff_integrable_sq ((Complex.continuous_re.measurable.comp hψM).aestronglyMeasurable)).mpr
      (real_imag_sq_integrable _ hψM hψI).1)
    hRealConv
    (fun k X => (q (γ k) p X).re)
    (fun k => (memLp_two_iff_integrable_sq ((Complex.continuous_re.measurable.comp (hq (γ k) p).1).aestronglyMeasurable)).mpr
      (real_imag_sq_integrable _ (hq (γ k) p).1 (hq (γ k) p).2.1).1)
    (fun k => (hq (γ k) p).2.2.1) (hOwn (Sum.inl p))
  have hImag (p : PhysicalAxis d n) := weak_derivative_of_L2_limit_and_coordinate_energy_limit
    (FermionicReservoir.latticeCoordinateDirection p.1 p.2)
    (fun k X => (u (γ k) X).im) (fun X => (ψ X).im)
    (fun k => (memLp_two_iff_integrable_sq ((Complex.continuous_im.measurable.comp (hu (γ k))).aestronglyMeasurable)).mpr
      (real_imag_sq_integrable _ (hu (γ k)) (hU (γ k))).2)
    ((memLp_two_iff_integrable_sq ((Complex.continuous_im.measurable.comp hψM).aestronglyMeasurable)).mpr
      (real_imag_sq_integrable _ hψM hψI).2)
    hImagConv
    (fun k X => (q (γ k) p X).im)
    (fun k => (memLp_two_iff_integrable_sq ((Complex.continuous_im.measurable.comp (hq (γ k) p).1).aestronglyMeasurable)).mpr
      (real_imag_sq_integrable _ (hq (γ k) p).1 (hq (γ k) p).2.1).2)
    (fun k => (hq (γ k) p).2.2.2) (hOwn (Sum.inr p))
  choose gR hgRM hgRI hgRW hgRE using hReal
  choose gI hgIM hgII hgIW hgIE using hImag
  let g (p : PhysicalAxis d n) (X : PhysicalConfig d n) := (gR p X:ℂ)+Complex.I*(gI p X:ℂ)
  have hGR (p : PhysicalAxis d n) (X : PhysicalConfig d n) : (g p X).re = gR p X := by simp [g,Complex.mul_re]
  have hGI (p : PhysicalAxis d n) (X : PhysicalConfig d n) : (g p X).im = gI p X := by simp [g,Complex.mul_im]
  have hGP (p : PhysicalAxis d n) :
      Measurable (g p) ∧ Integrable (complexConfigurationProbability (g p)) volume ∧
        complexPhysicalWeakDerivative p ψ (g p) := by
    refine ⟨(Complex.continuous_ofReal.measurable.comp (hgRM p)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hgIM p))),?_,?_,?_⟩
    · change Integrable (fun X => Complex.normSq (g p X)) volume
      simpa only [Complex.normSq_apply,hGR,hGI,pow_two,Pi.add_apply] using
        (hgRI p).add (hgII p)
    · simpa only [hGR] using hgRW p
    · simpa only [hGI] using hgIW p
  have hKFinal : actualComplexKinetic g ≤ ∑ p, E₀ p := by
    rw [split_kinetic g (fun p => by simpa only [hGR] using hgRI p)
      (fun p => by simpa only [hGI] using hgII p), Fintype.sum_sum_type]
    simp only [hGR,hGI]
    exact add_le_add (Finset.sum_le_sum (fun p _ => hgRE p)) (Finset.sum_le_sum (fun p _ => hgIE p))
  refine ⟨ψ,hψM,hψI,hψNorm,hψAnti,hψρ,hψV,g,hGP,?_⟩
  unfold actualPureCost
  linarith only [hKFinal,hVUpper]

end FermionicCompactness
