import FermionicRecovery.ExactPureWeakMerge
import FermionicReservoir.LocalizedPureReservoir

/-!
# One-scale exact pure repair using the actual constructed reservoir
The residual root and its weak kinetic witnesses must still come from
the physical masked deficit. Given those inputs at a scale δ, the
correction itself is *constructed*, not an assumed state. It is cast
from a real pure spinless reservoir and added on disjoint support to one
complex wavefunction with exact normalization, true density and weak H¹.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1000000
variable {d n : ℕ}

theorem literal_pure_one_scale_repair
    (δ : ℝ) (hδ : 0 < δ)
    (u : PhysicalConfig d n → ℂ) (hu : Measurable u)
    (hU : Integrable (complexConfigurationProbability u) volume)
    (hAnti : complexSpinlessAntisymmetric u)
    (q : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hQ : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p u (q p))
    (hVan : ∀ᵐ X ∂volume, collisionDistance X ≤ δ → u X = 0)
    (b : AxisCell d → ℝ) (hbM : Measurable b) (hb : ∀ z, 0 ≤ b z)
    (hb₂ : Integrable (fun z => b z^2) (AxisCellVolume d))
    (e : Fin (d+1) → PhysicalPoint d → ℝ) (heM : ∀ i, Measurable (e i))
    (he₂ : ∀ i, Integrable (fun x => (e i x)^2) volume)
    (hE : ∀ i, IsWeakEuclidCoordDerivative i (b ∘ axisSplit d) (e i))
    (a : PhysicalPoint d → ℝ) (hMass : (∫ x, a x^2) = ((n+1:ℕ):ℝ))
    (hDeficit : (fun x => actualComplexPhysicalDensity u x + (b (axisSplit d x))^2)
      =ᵐ[volume] fun x => a x^2) :
    ∃ Ψ : PhysicalConfig d n → ℂ, ∃ g : PhysicalAxis d n → PhysicalConfig d n → ℂ,
      Measurable Ψ ∧ Integrable (complexConfigurationProbability Ψ) volume ∧
      (∫ X, complexConfigurationProbability Ψ X) = 1 ∧ complexSpinlessAntisymmetric Ψ ∧
      (actualComplexPhysicalDensity Ψ =ᵐ[volume] fun x => a x^2) ∧
      (∀ p, Measurable (g p) ∧ Integrable (complexConfigurationProbability (g p)) volume ∧
        complexPhysicalWeakDerivative p Ψ (g p)) ∧
      (∫ X, Complex.normSq (Ψ X-u X)) = (∫ z, b z^2 ∂(AxisCellVolume d))/((n+1:ℕ):ℝ) ∧
      (∑ p, ∫ X, Complex.normSq (g p X-q p X)) ≤
        localizedPureReservoirKineticConstant n d * actualRootKineticPlusLocalization δ b e := by
  obtain ⟨V,_,hVM,hVI,hVN,hVsign,hVS,hVD,gV,hG,hGK⟩ :=
    literal_localized_pure_spinless_reservoir (n := n) hδ b hbM hb hb₂ e heM he₂ hE
  let v (X : PhysicalConfig d n) : ℂ := (V X : ℂ)
  let r (p : PhysicalAxis d n) (X : PhysicalConfig d n) : ℂ := (gV p.1 p.2 X : ℂ)
  have hPV (X : PhysicalConfig d n) : complexConfigurationProbability v X = (V X)^2 := by
    change Complex.normSq (V X : ℂ) = (V X)^2
    rw [Complex.normSq_ofReal,pow_two]
  have hVmeas : Measurable v := Complex.continuous_ofReal.measurable.comp hVM
  have hVint : Integrable (complexConfigurationProbability v) volume := by
    change Integrable (fun X => complexConfigurationProbability v X) volume
    simpa only [hPV] using hVI
  have hVAnti : complexSpinlessAntisymmetric v := by
    intro σ
    refine Eventually.of_forall fun X => ?_
    change ((V (X ∘ σ) : ℝ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ)*(V X : ℂ)
    rw [hVsign X σ,Complex.ofReal_mul,Complex.ofReal_intCast]
  have hVexact : actualComplexPhysicalDensity v =ᵐ[volume] fun x => (b (axisSplit d x))^2 := by
    filter_upwards [hVD] with x hx
    change ((n+1:ℕ):ℝ)*(∫ y : Fin n → PhysicalPoint d,
      complexConfigurationProbability v (Fin.cons x y)) = (b (axisSplit d x))^2
    simpa only [hPV] using hx
  have hDif : ∀ᵐ X ∂volume, u X = 0 ∨ v X = 0 := by
    filter_upwards [hVan] with X hx
    by_cases hc : collisionDistance X ≤ δ
    · exact Or.inl (hx hc)
    · have hAbove := lt_of_not_ge hc
      have hVzero := hVS X (by linarith only [hδ,hAbove])
      exact Or.inr (by simp only [v,hVzero,Complex.ofReal_zero])
  have hTarget : (fun x => actualComplexPhysicalDensity u x+actualComplexPhysicalDensity v x)
      =ᵐ[volume] (fun x => a x^2) := by
    filter_upwards [hVexact,hDeficit] with x hx hD
    change actualComplexPhysicalDensity v x = (b (axisSplit d x))^2 at hx
    change actualComplexPhysicalDensity u x+(b (axisSplit d x))^2 = a x^2 at hD
    change actualComplexPhysicalDensity u x+actualComplexPhysicalDensity v x = a x^2
    rw [hx]
    exact hD
  have hRepaired := pure_repair_is_one_normalized_exact_state u v a hu hVmeas hU hVint hAnti hVAnti
    hDif hTarget hMass
  have hR (p : PhysicalAxis d n) : Measurable (r p) ∧
      Integrable (complexConfigurationProbability (r p)) volume ∧
      complexPhysicalWeakDerivative p v (r p) := by
    obtain ⟨hrM,hr₂,hrW⟩ := hG p.1 p.2
    refine ⟨Complex.continuous_ofReal.measurable.comp hrM,?_,?_,?_⟩
    · change Integrable (fun X => Complex.normSq (gV p.1 p.2 X : ℂ)) volume
      simpa only [Complex.normSq_ofReal,← pow_two] using hr₂
    · simpa only [v,r,Complex.ofReal_re] using hrW
    · intro φ hφ hK
      simp only [v,r,Complex.ofReal_im,mul_zero,integral_zero,neg_zero]
  have hWeak := exactComplexPhysicalWeakStateAdd u v q r hu hVmeas hU hVint hQ hR
  have hCost : actualComplexKinetic r ≤
      localizedPureReservoirKineticConstant n d * actualRootKineticPlusLocalization δ b e := by
    unfold actualComplexKinetic
    simpa only [Fintype.sum_prod_type,r,Complex.normSq_ofReal,← pow_two] using hGK
  have hDist := exact_repair_distance_eq_residual_cost u v q r
  obtain ⟨hM,hI,hN,hS,hD⟩ := hRepaired
  refine ⟨u+v,fun p => q p+r p,hM,hI,hN,hS,hD,hWeak,?_,?_⟩
  · exact hDist.1.trans (by simpa only [hPV] using hVN)
  · exact hDist.2.le.trans hCost

end FermionicRecovery
