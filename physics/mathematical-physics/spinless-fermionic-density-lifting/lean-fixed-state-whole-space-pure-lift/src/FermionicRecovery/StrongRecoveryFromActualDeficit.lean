import FermionicRecovery.LiteralOneScalePureRepair

/-!
# Exact pure strong recovery once the genuine small deficit is available

Given actual cut states tending strongly to the prescribed state, and
their exact density deficit with a vanishing root kinetic+scaled mass
budget, construct a sequence of single repaired states using the proved
one-scale pure reservoir. This does not assume the repaired states, and
it does not yet establish the small deficit premise from density-root
convergence. The actual kinetic distance is the full sum of squares
of differences of Cartesian weak derivatives of the same states.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1050000

variable {d n : ℕ}

noncomputable def actualPureH1DiffSq
    (u v : PhysicalConfig d n → ℂ)
    (q r : PhysicalAxis d n → PhysicalConfig d n → ℂ) : ℝ :=
  (∫ X, Complex.normSq (u X-v X)) + (∑ p, ∫ X, Complex.normSq (q p X-r p X))

theorem actualPureH1DiffSq_nonneg
    (u v : PhysicalConfig d n → ℂ) (q r : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    0 ≤ actualPureH1DiffSq u v q r :=
  add_nonneg (integral_nonneg (fun _ => Complex.normSq_nonneg _))
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Complex.normSq_nonneg _)

private theorem pureComplexNormSq_triangle (a b c : ℂ) :
    Complex.normSq (a-c) ≤ 2*(Complex.normSq (a-b)+Complex.normSq (b-c)) := by
  simp only [Complex.normSq_eq_norm_sq]
  have hT : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by simpa only [dist_eq_norm] using dist_triangle a b c
  have hSq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hT
  exact hSq.trans (by nlinarith only [sq_nonneg (‖a-b‖-‖b-c‖)])

private theorem actualL2Complex_triangle_sq (u v w : PhysicalConfig d n → ℂ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    (∫ X, Complex.normSq (u X-w X)) ≤
      2*((∫ X, Complex.normSq (u X-v X))+(∫ X, Complex.normSq (v X-w X))) := by
  have hI (f g : PhysicalConfig d n → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
      Integrable (fun X => Complex.normSq (f X-g X)) volume := by
    have hD := hf.sub hg
    simpa only [Complex.normSq_eq_norm_sq,Pi.sub_apply] using
      (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  rw [← integral_add (hI u v hu hv) (hI v w hv hw),← integral_const_mul]
  exact integral_mono (hI u w hu hw) (((hI u v hu hv).add (hI v w hv hw)).const_mul _)
    (fun X => pureComplexNormSq_triangle _ _ _)

theorem actualPureH1DiffSq_triangle
    (u v w : PhysicalConfig d n → ℂ)
    (q r z : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hq : ∀ p, MemLp (q p) 2 volume) (hr : ∀ p, MemLp (r p) 2 volume)
    (hz : ∀ p, MemLp (z p) 2 volume) :
    actualPureH1DiffSq u w q z ≤
      2*(actualPureH1DiffSq u v q r+actualPureH1DiffSq v w r z) := by
  unfold actualPureH1DiffSq
  have hState := actualL2Complex_triangle_sq u v w hu hv hw
  have hDeriv : (∑ p, ∫ X, Complex.normSq (q p X-z p X)) ≤
      2*((∑ p, ∫ X, Complex.normSq (q p X-r p X))+(∑ p, ∫ X, Complex.normSq (r p X-z p X))) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => actualL2Complex_triangle_sq _ _ _ (hq p) (hr p) (hz p))
  linarith only [hState,hDeriv]

private theorem true_axis_mass_le_scaled_cost (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (b : AxisCell d → ℝ) (e : Fin (d+1) → PhysicalPoint d → ℝ) :
    (∫ z, b z^2 ∂(AxisCellVolume d))/((n+1:ℕ):ℝ) ≤
      actualRootKineticPlusLocalization δ b e := by
  let M := ∫ z, b z^2 ∂(AxisCellVolume d)
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hN : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hSq : δ^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hδ.le zero_le_one).mpr hδ'
  have hInv : 1 ≤ (δ^2)⁻¹ := (one_le_inv₀ (by positivity)).mpr hSq
  have hCast : (∫ x : PhysicalPoint d, (b (axisSplit d x))^2) = M :=
    (axisSplit_measurePreserving d).integral_comp' (fun z => b z^2)
  calc
    _ ≤ M := div_le_self hM hN
    _ ≤ (δ^2)⁻¹*M := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hInv hM
    _ ≤ _ := by
      unfold actualRootKineticPlusLocalization
      rw [hCast]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _))

theorem strong_pure_recovery_from_small_exact_deficits
    (u₀ : PhysicalConfig d n → ℂ) (q₀ : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hu₀ : MemLp u₀ 2 volume) (hq₀ : ∀ p, MemLp (q₀ p) 2 volume)
    (u : ℕ → PhysicalConfig d n → ℂ) (q : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hu : ∀ k, Measurable (u k))
    (hU : ∀ k, Integrable (complexConfigurationProbability (u k)) volume)
    (hAnti : ∀ k, complexSpinlessAntisymmetric (u k))
    (hQ : ∀ k p, Measurable (q k p) ∧ Integrable (complexConfigurationProbability (q k p)) volume ∧
      complexPhysicalWeakDerivative p (u k) (q k p))
    (hKept : Tendsto (fun k => actualPureH1DiffSq (u k) u₀ (q k) q₀) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1)
    (hVan : ∀ k, ∀ᵐ X ∂volume, collisionDistance X ≤ δ k → u k X = 0)
    (b : ℕ → AxisCell d → ℝ) (hbM : ∀ k, Measurable (b k)) (hb : ∀ k z, 0 ≤ b k z)
    (hb₂ : ∀ k, Integrable (fun z => b k z^2) (AxisCellVolume d))
    (e : ℕ → Fin (d+1) → PhysicalPoint d → ℝ) (heM : ∀ k i, Measurable (e k i))
    (he₂ : ∀ k i, Integrable (fun x => (e k i x)^2) volume)
    (hE : ∀ k i, IsWeakEuclidCoordDerivative i (b k ∘ axisSplit d) (e k i))
    (a : ℕ → PhysicalPoint d → ℝ) (hMass : ∀ k, (∫ x, a k x^2) = ((n+1:ℕ):ℝ))
    (hDeficit : ∀ k, (fun x => actualComplexPhysicalDensity (u k) x + (b k (axisSplit d x))^2)
      =ᵐ[volume] fun x => a k x^2)
    (hSmall : Tendsto (fun k => actualRootKineticPlusLocalization (δ k) (b k) (e k)) atTop (𝓝 0)) :
    ∃ Ψ : ℕ → PhysicalConfig d n → ℂ, ∃ g : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
      (∀ k, Measurable (Ψ k) ∧ Integrable (complexConfigurationProbability (Ψ k)) volume ∧
        (∫ X, complexConfigurationProbability (Ψ k) X) = 1 ∧ complexSpinlessAntisymmetric (Ψ k) ∧
        (actualComplexPhysicalDensity (Ψ k) =ᵐ[volume] fun x => a k x^2)) ∧
      (∀ k p, Measurable (g k p) ∧ Integrable (complexConfigurationProbability (g k p)) volume ∧
        complexPhysicalWeakDerivative p (Ψ k) (g k p)) ∧
      Tendsto (fun k => actualPureH1DiffSq (Ψ k) u₀ (g k) q₀) atTop (𝓝 0) := by
  have hAll (k : ℕ) :=
    literal_pure_one_scale_repair (δ k) (hδ k) (u k) (hu k) (hU k) (hAnti k) (q k)
      (hQ k) (hVan k) (b k) (hbM k) (hb k) (hb₂ k) (e k) (heM k) (he₂ k) (hE k)
      (a k) (hMass k) (hDeficit k)
  choose Ψ g hΨM hΨI hΨN hΨS hΨD hg hDist hKDist using hAll
  let C := localizedPureReservoirKineticConstant n d
  have hDiff (k : ℕ) : actualPureH1DiffSq (Ψ k) (u k) (g k) (q k) ≤
      (1+C)*actualRootKineticPlusLocalization (δ k) (b k) (e k) := by
    unfold actualPureH1DiffSq
    rw [hDist k,add_mul,one_mul]
    exact add_le_add (true_axis_mass_le_scaled_cost (n := n) (δ k) (hδ k) (hδ' k) (b k) (e k)) (hKDist k)
  have hBound : Tendsto
      (fun k => 2*((1+C)*actualRootKineticPlusLocalization (δ k) (b k) (e k) +
        actualPureH1DiffSq (u k) u₀ (q k) q₀)) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using ((hSmall.const_mul (1+C)).add hKept).const_mul (2:ℝ)
  have hFinal : Tendsto (fun k => actualPureH1DiffSq (Ψ k) u₀ (g k) q₀) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => actualPureH1DiffSq_nonneg _ _ _ _) (fun k => ?_) hBound
    have hT := actualPureH1DiffSq_triangle (Ψ k) (u k) u₀ (g k) (q k) q₀
      (actual_complex_power_memLp (Ψ k) (hΨM k) (hΨI k))
      (actual_complex_power_memLp (u k) (hu k) (hU k)) hu₀
      (fun p => actual_complex_power_memLp (g k p) (hg k p).1 (hg k p).2.1)
      (fun p => actual_complex_power_memLp (q k p) (hQ k p).1 (hQ k p).2.1) hq₀
    exact hT.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hDiff k) _) (by norm_num))
  exact ⟨Ψ,g,(fun k => ⟨hΨM k,hΨI k,hΨN k,hΨS k,hΨD k⟩),hg,hFinal⟩

end FermionicRecovery
