import FermionicCompactness.PhysicalPureL2Compactness
import FermionicCompactness.RootConvergenceTightensConfiguration
import Mathlib.Analysis.Complex.Basic

/-!
# Actual complex spinless pure configuration compactness

The two real coordinate components are taken from the same complex state.
No real-state reduction, supplied compactness, or separate marginal norm
premise is used. Both components inherit tightness from the identical
physical one-body density. The conclusion strongly converges the original
complex wavefunctions, not just their densities.
-/
open MeasureTheory Filter Set Function
open scoped Topology BigOperators
namespace FermionicCompactness
set_option maxHeartbeats 900000

variable {d n : ℕ}

abbrev complexConfigurationProbability (ψ : PhysicalConfig d n → ℂ) : PhysicalConfig d n → ℝ :=
  fun X => Complex.normSq (ψ X)

noncomputable abbrev actualComplexPhysicalDensity (ψ : PhysicalConfig d n → ℂ) : PhysicalPoint d → ℝ :=
  physicalOneBodyIntensity volume (complexConfigurationProbability ψ)

def complexPhysicalWeakDerivative (p : PhysicalAxis d n) (ψ q : PhysicalConfig d n → ℂ) : Prop :=
  FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
    (FermionicReservoir.latticeCoordinateDirection p.1 p.2) (fun x => (ψ x).re) (fun x => (q x).re) ∧
  FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
    (FermionicReservoir.latticeCoordinateDirection p.1 p.2) (fun x => (ψ x).im) (fun x => (q x).im)

def complexSpinlessAntisymmetric (ψ : PhysicalConfig d n → ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n+1)), (fun X => ψ (X ∘ σ)) =ᵐ[volume]
    (fun X => ((Equiv.Perm.sign σ : ℤ) : ℂ)*ψ X)

theorem complexConfigurationProbability_permute
    (ψ : PhysicalConfig d n → ℂ) (hψ : complexSpinlessAntisymmetric ψ)
    (σ : Equiv.Perm (Fin (n+1))) :
    (fun X : PhysicalConfig d n => complexConfigurationProbability ψ (X ∘ σ)) =ᵐ[volume]
      complexConfigurationProbability ψ := by
  filter_upwards [hψ σ] with X hX
  change Complex.normSq (ψ (X ∘ σ)) = Complex.normSq (ψ X)
  rw [hX]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem component_squares_le_complexProbability (z : ℂ) :
    z.re^2 ≤ Complex.normSq z ∧ z.im^2 ≤ Complex.normSq z := by
  simp only [Complex.normSq_apply, ← sq]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),le_add_of_nonneg_left (sq_nonneg _)⟩

private theorem weak_components_l2 (g : PhysicalConfig d n → ℂ) (hg : Measurable g)
    (hIg : Integrable (fun X => Complex.normSq (g X)) volume) :
    Integrable (fun X => (g X).re^2) volume ∧ Integrable (fun X => (g X).im^2) volume := by
  constructor
  · apply hIg.mono' ((Complex.continuous_re.measurable.comp hg).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (g X)).1
  · apply hIg.mono' ((Complex.continuous_im.measurable.comp hg).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (g X)).2

private theorem dist_realL2_sq
    (f : PhysicalConfig d n → ℝ) (hf : MemLp f 2 volume)
    (G : Lp ℝ 2 (volume : Measure (PhysicalConfig d n))) :
    (dist (hf.toLp f) G)^2 = ∫ X, (f X-G X)^2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) G, hf.coeFn_toLp] with X hSub hF
  change ((hf.toLp f - G : Lp ℝ 2 _) : PhysicalConfig d n → ℝ) X =
    ((hf.toLp f : Lp ℝ 2 _) : PhysicalConfig d n → ℝ) X-G X at hSub
  have hS : (hf.toLp f-G : Lp ℝ 2 (volume : Measure (PhysicalConfig d n))) X = f X-G X := by
    rw [hSub, hF]
  rw [real_inner_self_eq_norm_sq, hS, Real.norm_eq_abs, sq_abs]

private theorem actual_L2sq_tendsto_of_strong_Lp
    (f : ℕ → PhysicalConfig d n → ℝ) (hf : ∀ k, MemLp (f k) 2 volume)
    (G : Lp ℝ 2 (volume : Measure (PhysicalConfig d n)))
    (h : Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 G)) :
    Tendsto (fun k => ∫ X, (f k X-G X)^2) atTop (𝓝 0) := by
  have hD := ((tendsto_iff_dist_tendsto_zero.mp h).pow 2)
  refine (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hD :
    Tendsto (fun k => (dist ((hf k).toLp (f k)) G)^2) atTop (𝓝 0)).congr ?_
  intro k
  exact dist_realL2_sq (f k) (hf k) G

/-- Whole-space true complex compactness using the common exact target density.
The weak Cartesian gradient is encoded in its two real components. The
kinetic bound uses the full complex q and never replaces it by L² mass. -/
theorem complex_pure_strong_subsequence_from_density_roots_and_actual_kinetic
    (u : ℕ → PhysicalConfig d n → ℂ) (hu : ∀ k, Measurable (u k))
    (hI : ∀ k, Integrable (complexConfigurationProbability (u k)) volume)
    (hPerm : ∀ k, complexSpinlessAntisymmetric (u k))
    (a : ℕ → PhysicalPoint d → ℝ) (a₀ : PhysicalPoint d → ℝ)
    (ha : ∀ k, Measurable (a k)) (ha₀ : Measurable a₀)
    (haI : ∀ k, Integrable (fun x => (a k x)^2) volume)
    (haI₀ : Integrable (fun x => a₀ x^2) volume)
    (hρ : ∀ k, actualComplexPhysicalDensity (u k) =ᵐ[volume] fun x => a k x^2)
    (haConv : Tendsto (fun k => ∫ x, (a k x-a₀ x)^2) atTop (𝓝 0))
    (q : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hq : ∀ k p, Measurable (q k p) ∧ Integrable (complexConfigurationProbability (q k p)) volume ∧
      complexPhysicalWeakDerivative p (u k) (q k p))
    (A K : ℝ) (hK : 0 ≤ K)
    (hMass : ∀ k, (∫ X, complexConfigurationProbability (u k) X) ≤ A)
    (hEnergy : ∀ k, (∑ p, ∫ X, complexConfigurationProbability (q k p) X) ≤ K) :
    ∃ ψ : PhysicalConfig d n → ℂ, Measurable ψ ∧
      Integrable (complexConfigurationProbability ψ) volume ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => ∫ X, Complex.normSq (u (φ k) X-ψ X)) atTop (𝓝 0) := by
  let U (k : ℕ) (X : PhysicalConfig d n) := (u k X).re
  let V (k : ℕ) (X : PhysicalConfig d n) := (u k X).im
  let Q (k : ℕ) (p : PhysicalAxis d n) (X : PhysicalConfig d n) := (q k p X).re
  let T (k : ℕ) (p : PhysicalAxis d n) (X : PhysicalConfig d n) := (q k p X).im
  have huR (k : ℕ) : Measurable (U k) := Complex.continuous_re.measurable.comp (hu k)
  have huI (k : ℕ) : Measurable (V k) := Complex.continuous_im.measurable.comp (hu k)
  have hIR (k : ℕ) : Integrable (fun X => U k X^2) volume :=
    (weak_components_l2 (u k) (hu k) (hI k)).1
  have hII (k : ℕ) : Integrable (fun X => V k X^2) volume :=
    (weak_components_l2 (u k) (hu k) (hI k)).2
  have hRQ (k : ℕ) (p : PhysicalAxis d n) :
      Measurable (Q k p) ∧ Integrable (fun X => Q k p X^2) volume ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
        (FermionicReservoir.latticeCoordinateDirection p.1 p.2) (U k) (Q k p) :=
    ⟨Complex.continuous_re.measurable.comp (hq k p).1,
      (weak_components_l2 (q k p) (hq k p).1 (hq k p).2.1).1,(hq k p).2.2.1⟩
  have hIT (k : ℕ) (p : PhysicalAxis d n) :
      Measurable (T k p) ∧ Integrable (fun X => T k p X^2) volume ∧
      FermionicReservoir.IsWeakDirectionalDerivative (μ := volume)
        (FermionicReservoir.latticeCoordinateDirection p.1 p.2) (V k) (T k p) :=
    ⟨Complex.continuous_im.measurable.comp (hq k p).1,
      (weak_components_l2 (q k p) (hq k p).1 (hq k p).2.1).2,(hq k p).2.2.2⟩
  have hKR (k : ℕ) : (∑ p, ∫ X, (Q k p X)^2) ≤ K :=
    (Finset.sum_le_sum fun p _ => integral_mono (hRQ k p).2.1 (hq k p).2.1
      (fun X => (component_squares_le_complexProbability (q k p X)).1)).trans (hEnergy k)
  have hKI (k : ℕ) : (∑ p, ∫ X, (T k p X)^2) ≤ K :=
    (Finset.sum_le_sum fun p _ => integral_mono (hIT k p).2.1 (hq k p).2.1
      (fun X => (component_squares_le_complexProbability (q k p X)).2)).trans (hEnergy k)
  have hMR (k : ℕ) : (∫ X, U k X^2) ≤ A :=
    (integral_mono (hIR k) (hI k) (fun X => (component_squares_le_complexProbability (u k X)).1)).trans (hMass k)
  have hMI (k : ℕ) : (∫ X, V k X^2) ≤ A :=
    (integral_mono (hII k) (hI k) (fun X => (component_squares_le_complexProbability (u k X)).2)).trans (hMass k)
  have hTight (η : ℝ) (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ ∀ k,
      (∫ X in (configurationCube d n (-R) R)ᶜ, complexConfigurationProbability (u k) X) ≤ η := by
    obtain ⟨R,hR,hTail⟩ := all_root_density_tails_uniform_from_L2 a a₀ ha ha₀ haI haI₀ haConv hη
    refine ⟨R,hR,fun k => ?_⟩
    exact (configuration_cube_tail_from_own_one_body_density _
      (hI k) (fun X => Complex.normSq_nonneg _) (complexConfigurationProbability_permute _ (hPerm k))
      (a k) (hρ k) R).trans (hTail k)
  have hTightR (η : ℝ) (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ ∀ k,
      (∫ X in (configurationCube d n (-R) R)ᶜ, U k X^2) ≤ η := by
    obtain ⟨R,hR,hP⟩ := hTight η hη
    exact ⟨R,hR,fun k => (integral_mono (hIR k).integrableOn (hI k).integrableOn
      (fun X => (component_squares_le_complexProbability (u k X)).1)).trans (hP k)⟩
  have hTightI (η : ℝ) (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ ∀ k,
      (∫ X in (configurationCube d n (-R) R)ᶜ, V k X^2) ≤ η := by
    obtain ⟨R,hR,hP⟩ := hTight η hη
    exact ⟨R,hR,fun k => (integral_mono (hII k).integrableOn (hI k).integrableOn
      (fun X => (component_squares_le_complexProbability (u k X)).2)).trans (hP k)⟩
  obtain ⟨R,φ,hφ,hφL⟩ :=
    strongL2_subsequence_of_physical_weak_kinetic_and_cube_tightness U huR hIR Q hRQ A K hK hMR hKR hTightR
  obtain ⟨S,θ,hθ,hθL⟩ :=
    strongL2_subsequence_of_physical_weak_kinetic_and_cube_tightness
      (V ∘ φ) (fun k => huI (φ k)) (fun k => hII (φ k)) (T ∘ φ) (fun k p => hIT (φ k) p) A K hK
      (fun k => hMI (φ k)) (fun k => hKI (φ k)) (fun η hη => by
        obtain ⟨r,hr,hp⟩ := hTightI η hη; exact ⟨r,hr,fun k => hp (φ k)⟩)
  let ζ := φ ∘ θ
  have hρR := actual_L2sq_tendsto_of_strong_Lp (U ∘ ζ)
    (fun k => (memLp_two_iff_integrable_sq (huR (ζ k)).aestronglyMeasurable).mpr (hIR (ζ k)))
    R (hφL.comp hθ.tendsto_atTop)
  have hρI := actual_L2sq_tendsto_of_strong_Lp (V ∘ ζ)
    (fun k => (memLp_two_iff_integrable_sq (huI (ζ k)).aestronglyMeasurable).mpr (hII (ζ k)))
    S hθL
  let ψ (X : PhysicalConfig d n) := (R X : ℂ)+Complex.I*(S X : ℂ)
  have hR := (Lp.memLp R).integrable_sq
  have hS := (Lp.memLp S).integrable_sq
  have hψM : Measurable ψ :=
    (Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable R).measurable).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable S).measurable))
  have hψR (X : PhysicalConfig d n) : (ψ X).re = R X := by simp [ψ, Complex.mul_re]
  have hψI (X : PhysicalConfig d n) : (ψ X).im = S X := by simp [ψ, Complex.mul_im]
  have hψI₂ : Integrable (complexConfigurationProbability ψ) volume := by
    change Integrable (fun X => Complex.normSq (ψ X)) volume
    simp only [Complex.normSq_apply, hψR, hψI, ← pow_two]
    exact hR.add hS
  refine ⟨ψ,hψM,hψI₂,ζ,hφ.comp hθ,?_⟩
  have hIntegrals (k : ℕ) :
      (∫ X, Complex.normSq (u (ζ k) X-ψ X)) =
        (∫ X, (U (ζ k) X-R X)^2)+(∫ X, (V (ζ k) X-S X)^2) := by
    have hR' := (((memLp_two_iff_integrable_sq (huR (ζ k)).aestronglyMeasurable).mpr (hIR (ζ k))).sub
      (Lp.memLp R)).integrable_sq
    have hS' := (((memLp_two_iff_integrable_sq (huI (ζ k)).aestronglyMeasurable).mpr (hII (ζ k))).sub
      (Lp.memLp S)).integrable_sq
    trans ∫ X, (U (ζ k) X-R X)^2+(V (ζ k) X-S X)^2
    · apply integral_congr_ae
      exact Eventually.of_forall (fun X => by
        simp [Complex.normSq_apply, hψR, hψI, U, V, pow_two])
    · exact integral_add hR' hS'
  simpa only [Function.comp_apply, ← hIntegrals, add_zero] using hρR.add hρI

end FermionicCompactness
