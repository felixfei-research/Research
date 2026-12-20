import FermionicRecovery.ActualPureRecoveryDiagonal

/-!
# Compose genuine small localization seeds into literal pure recovery
No default competitor is supplied: it comes from the proved §2 repair
with zero kept state. Given genuine admissible small seeds from the
physical localization estimates, the diagonal returns one actual
normalized antisymmetric state for every original target density.
-/
open MeasureTheory Set Filter Function
open scoped Topology BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1200000

variable {d n : ℕ}

structure ActualPhysicalRecoverySeed
    (a : PhysicalPoint d → ℝ)
    (u₀ : PhysicalConfig d n → ℂ) (q₀ : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (η : ℝ) where
  δ : ℝ
  radiusPositive : 0 < δ
  radiusSmall : δ ≤ 1
  kept : PhysicalConfig d n → ℂ
  keptDerivative : PhysicalAxis d n → PhysicalConfig d n → ℂ
  keptMeasurable : Measurable kept
  keptIntegrable : Integrable (complexConfigurationProbability kept) volume
  keptAntisymmetry : complexSpinlessAntisymmetric kept
  keptWeak : ∀ p, Measurable (keptDerivative p) ∧
    Integrable (complexConfigurationProbability (keptDerivative p)) volume ∧
    complexPhysicalWeakDerivative p kept (keptDerivative p)
  keptVanishes : ∀ᵐ X ∂volume, collisionDistance X ≤ δ → kept X=0
  root : AxisCell d → ℝ
  rootDerivative : Fin (d+1) → PhysicalPoint d → ℝ
  rootMeasurable : Measurable root
  rootNonnegative : ∀ x, 0 ≤ root x
  rootIntegrable : Integrable (fun x => (root x)^2) (AxisCellVolume d)
  rootDerivativeMeasurable : ∀ i, Measurable (rootDerivative i)
  rootDerivativeIntegrable : ∀ i, Integrable (fun x => (rootDerivative i x)^2) volume
  rootWeak : ∀ i, IsWeakEuclidCoordDerivative i (root ∘ axisSplit d) (rootDerivative i)
  exactPhysicalDensity :
    (fun x => actualComplexPhysicalDensity kept x+(root (axisSplit d x))^2) =ᵐ[volume] (fun x => a x^2)
  totalSmall :
    actualPureH1DiffSq kept u₀ keptDerivative q₀+actualRootKineticPlusLocalization δ root rootDerivative < η

private theorem literal_pure_default_from_actual_root
    (a : PhysicalPoint d → ℝ) (r : Fin (d+1) → PhysicalPoint d → ℝ)
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (ha₂ : Integrable (fun x => a x^2) volume)
    (hR : ∀ i, Measurable (r i) ∧ Integrable (fun x => (r i x)^2) volume ∧ IsWeakEuclidCoordDerivative i a (r i))
    (hM : (∫ x, a x^2) = ((n+1:ℕ):ℝ)) :
    ∃ Ψ : PhysicalConfig d n → ℂ, ∃ g : PhysicalAxis d n → PhysicalConfig d n → ℂ,
      LiteralNormalizedWeakPureAt a Ψ g := by
  let b : AxisCell d → ℝ := a ∘ (axisSplit d).symm
  let z : PhysicalConfig d n → ℂ := fun _ => 0
  let q : PhysicalAxis d n → PhysicalConfig d n → ℂ := fun _ _ => 0
  have hbC : b ∘ axisSplit d = a := by funext x; simp [b,Function.comp_apply]
  have hb₂ : Integrable (fun x => (b x)^2) (AxisCellVolume d) :=
    ((axisSplit_measurePreserving d).symm (axisSplit d)).integrable_comp_of_integrable ha₂
  have hzM : Measurable z := measurable_const
  have hzI : Integrable (complexConfigurationProbability z) volume := by
    change Integrable (fun _ : PhysicalConfig d n => Complex.normSq (0:ℂ)) volume
    simpa only [Complex.normSq_zero] using
      (integrable_zero (PhysicalConfig d n) ℝ (volume : Measure (PhysicalConfig d n)))
  have hzA : complexSpinlessAntisymmetric z := fun σ => Eventually.of_forall (fun X => by simp [z])
  have hzW (p : PhysicalAxis d n) :
      Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p z (q p) := by
    refine ⟨measurable_const,hzI,?_⟩
    unfold complexPhysicalWeakDerivative
    constructor <;> intro φ hφ hK <;> simp [z,q]
  have hD :
      (fun x => actualComplexPhysicalDensity z x+(b (axisSplit d x))^2) =ᵐ[volume] fun x => a x^2 := by
    apply Eventually.of_forall
    intro x
    simp [b,z,actualComplexPhysicalDensity,physicalOneBodyIntensity,firstMarginalIntensity,complexConfigurationProbability]
  obtain ⟨Ψ,g,hΨM,hΨ₂,hN,hA,hρ,hW,_,_⟩ := literal_pure_one_scale_repair 1 zero_lt_one z hzM hzI hzA
    q hzW (Eventually.of_forall fun _ _ => rfl) b (ha.comp (axisSplit d).symm.measurable)
    (fun x => ha₀ _) hb₂ r (fun i => (hR i).1) (fun i => (hR i).2.1)
    (fun i => by rw [hbC]; exact (hR i).2.2) a hM hD
  exact ⟨Ψ,g,hΨM,hΨ₂,hN,hA,hρ,hW⟩

private theorem literal_seed_mass_cost_bound {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (b : AxisCell d → ℝ) (e : Fin (d+1) → PhysicalPoint d → ℝ) :
    (∫ z, b z^2 ∂(AxisCellVolume d))/((n+1:ℕ):ℝ) ≤ actualRootKineticPlusLocalization δ b e := by
  let M := ∫ z, b z^2 ∂(AxisCellVolume d)
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hN : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hδ₂ : δ^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ hδ.le zero_le_one).mpr hδ₁
  have hInv : 1 ≤ (δ^2)⁻¹ := (one_le_inv₀ (by positivity)).mpr hδ₂
  have hCo : (∫ x : PhysicalPoint d, (b (axisSplit d x))^2)=M :=
    (axisSplit_measurePreserving d).integral_comp' (fun z => b z^2)
  calc
    _ ≤ M := div_le_self hM hN
    _ ≤ (δ^2)⁻¹*M := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hInv hM
    _ ≤ _ := by
      unfold actualRootKineticPlusLocalization
      rw [hCo]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _))

theorem literal_fixed_state_pure_H1_recovery_from_small_physical_tails
    (a : ℕ → PhysicalPoint d → ℝ) (r : ℕ → Fin (d+1) → PhysicalPoint d → ℝ)
    (ha : ∀ k, Measurable (a k)) (ha₀ : ∀ k x, 0 ≤ a k x)
    (ha₂ : ∀ k, Integrable (fun x => (a k x)^2) volume)
    (hr : ∀ k i, Measurable (r k i) ∧ Integrable (fun x => (r k i x)^2) volume ∧
      IsWeakEuclidCoordDerivative i (a k) (r k i))
    (hM : ∀ k, (∫ x, (a k x)^2)=((n+1:ℕ):ℝ))
    (u₀ : PhysicalConfig d n → ℂ) (q₀ : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hu₀ : MemLp u₀ 2 volume) (hq₀ : ∀ p, MemLp (q₀ p) 2 volume)
    (hTail : ∀ η : ℝ, 0<η → ∀ᶠ k in atTop, Nonempty (ActualPhysicalRecoverySeed (a k) u₀ q₀ η)) :
    ∃ Ψ : ℕ → PhysicalConfig d n → ℂ, ∃ g : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
      (∀ k, LiteralNormalizedWeakPureAt (a k) (Ψ k) (g k)) ∧
      Tendsto (fun k => actualPureH1DiffSq (Ψ k) u₀ (g k) q₀) atTop (𝓝 0) := by
  let C : ℝ := localizedPureReservoirKineticConstant n d
  have hC : 0 ≤ C := by
    unfold C localizedPureReservoirKineticConstant kineticReservoirPerCoordinateConstant kineticGridConstant
    have hDet := latticeDetNormalizationSq_nonneg n
    positivity
  have hO : 0 < 2*(1+C) := by positivity
  apply literal_whole_sequence_pure_recovery_of_fixed_tolerance a u₀ q₀
    (fun k => literal_pure_default_from_actual_root (a k) (r k) (ha k) (ha₀ k) (ha₂ k) (hr k) (hM k))
  intro η hη
  let e := η/(2*(1+C))
  have he : 0 < e := div_pos hη hO
  filter_upwards [hTail e he] with k hSeed
  obtain ⟨s⟩ := hSeed
  obtain ⟨Ψ,g,hΨM,hΨI,hΨN,hΨA,hΨD,hg,hDist,hKDist⟩ :=
    literal_pure_one_scale_repair s.δ s.radiusPositive s.kept s.keptMeasurable s.keptIntegrable
      s.keptAntisymmetry s.keptDerivative s.keptWeak s.keptVanishes s.root s.rootMeasurable
      s.rootNonnegative s.rootIntegrable s.rootDerivative s.rootDerivativeMeasurable s.rootDerivativeIntegrable
      s.rootWeak (a k) (hM k) s.exactPhysicalDensity
  refine ⟨Ψ,g,⟨hΨM,hΨI,hΨN,hΨA,hΨD,hg⟩,?_⟩
  let P := actualRootKineticPlusLocalization s.δ s.root s.rootDerivative
  let E := actualPureH1DiffSq s.kept u₀ s.keptDerivative q₀
  have hE : 0 ≤ E := actualPureH1DiffSq_nonneg _ _ _ _
  have hNear : actualPureH1DiffSq Ψ s.kept g s.keptDerivative ≤ (1+C)*P := by
    unfold actualPureH1DiffSq
    rw [hDist,add_mul,one_mul]
    exact add_le_add (literal_seed_mass_cost_bound (n := n) s.radiusPositive s.radiusSmall s.root s.rootDerivative) hKDist
  have hOuter := actualPureH1DiffSq_triangle Ψ s.kept u₀ g s.keptDerivative q₀
    (actual_complex_power_memLp Ψ hΨM hΨI) (actual_complex_power_memLp s.kept s.keptMeasurable s.keptIntegrable)
    hu₀ (fun p => actual_complex_power_memLp (g p) (hg p).1 (hg p).2.1)
    (fun p => actual_complex_power_memLp (s.keptDerivative p) (s.keptWeak p).1 (s.keptWeak p).2.1) hq₀
  calc
    _ ≤ 2*((1+C)*P+E) := hOuter.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hNear _) (by norm_num))
    _ ≤ (2*(1+C))*(E+P) := by nlinarith only [mul_nonneg hC hE]
    _ < (2*(1+C))*e := mul_lt_mul_of_pos_left s.totalSmall hO
    _ = η := by dsimp [e]; field_simp [hO.ne']

end FermionicRecovery
