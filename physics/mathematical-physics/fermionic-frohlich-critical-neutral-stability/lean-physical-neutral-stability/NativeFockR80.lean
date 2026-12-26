import NativeFockR79

/-! Integrate actual fixed-profile Fock coercivity over the physical
Lebesgue electronic configuration space. Integrability and the state
normalization are explicit, not postulated as scalar inequalities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Actual electronic configuration integral of the shifted Fock form.
This is the physical Eq. 4.4 estimate on normalized finite sectors.
Equality with the original Hamiltonian form after weak electronic
integration by parts, and conditional Hardy/LT absorption, remain
separate obligations. -/
theorem actual_fixed_physical_integrated_coercivity (K : ℕ) (c0 α C : ℝ) (hc0 : 0<c0) (hα : 0<α)
    (ψ : (ι → PhysSpace) → (n : ℕ) → Sector n → E)
    (p : (ι → PhysSpace) → ι → Fin 3 → (n : ℕ) → Sector n → E)
    (hψ : ∀ᵐ X ∂particleVolume ι, ∀ n ≤ K, MemLp (ψ X n) 2 (ν n))
    (hB : ∀ᵐ X ∂particleVolume ι, ∀ n ≤ K, Bosonic (ψ X n))
    (hp : ∀ᵐ X ∂particleVolume ι, ∀ i l n, n ≤ K → MemLp (p X i l n) 2 (ν n))
    (hC1 : 16*shortHUnitTrace fixedRadialH ≤ C)
    (hC2 : 4*shortRUnitTrace fixedRadialD + fixedScalarConstant ≤ C)
    (hcap : C*α*globalRadius c0 α ≤ 1/4)
    (hP : Integrable (fun X => finiteFockEnergy K (ψ X)) (particleVolume ι))
    (hNorm : (∫ X, finiteFockEnergy K (ψ X) ∂particleVolume ι) = 1)
    (hT : Integrable (fun X => physicalLocalKinetic K (p X)) (particleVolume ι))
    (hG : Integrable (fun X => shiftedNumberActual K (fixedLongShift X c0 α) (ψ X)) (particleVolume ι))
    (hQ : Integrable (fun X => frameRadiusCost X c0 α*finiteFockEnergy K (ψ X)) (particleVolume ι))
    (hH : Integrable (fun X => localShiftedFormPhysical K X c0 α fixedRadialH
      (fixedSelfRadiusDerivative X c0 α) fixedRadialD (fixedLongShift X c0 α) (ψ X) (p X)
      (fixedScalarPerState K X c0 α (ψ X))) (particleVolume ι)) :
    3/4*(∫ X, physicalLocalKinetic K (p X) ∂particleVolume ι) +
      1/2*(∫ X, shiftedNumberActual K (fixedLongShift X c0 α) (ψ X) ∂particleVolume ι) -
      C*α*(∫ X, frameRadiusCost X c0 α*finiteFockEnergy K (ψ X) ∂particleVolume ι) -
      C*α*globalRadius c0 α*(Fintype.card ι : ℝ) ≤
      ∫ X, localShiftedFormPhysical K X c0 α fixedRadialH (fixedSelfRadiusDerivative X c0 α)
        fixedRadialD (fixedLongShift X c0 α) (ψ X) (p X) (fixedScalarPerState K X c0 α (ψ X)) ∂particleVolume ι := by
  let μ := particleVolume ι
  let T : (ι → PhysSpace) → ℝ := fun X => physicalLocalKinetic K (p X)
  let G : (ι → PhysSpace) → ℝ := fun X => shiftedNumberActual K (fixedLongShift X c0 α) (ψ X)
  let P : (ι → PhysSpace) → ℝ := fun X => finiteFockEnergy K (ψ X)
  let Q : (ι → PhysSpace) → ℝ := fun X => frameRadiusCost X c0 α*P X
  let R := globalRadius c0 α
  let N := (Fintype.card ι : ℝ)
  let H : (ι → PhysSpace) → ℝ := fun X => localShiftedFormPhysical K X c0 α fixedRadialH
    (fixedSelfRadiusDerivative X c0 α) fixedRadialD (fixedLongShift X c0 α) (ψ X) (p X)
    (fixedScalarPerState K X c0 α (ψ X))
  let A : (ι → PhysSpace) → ℝ := fun X => 3/4*T X+1/2*G X-C*α*Q X-C*α*R*N*P X
  have hA : Integrable A μ :=
    (((hT.const_mul (3/4)).add (hG.const_mul (1/2))).sub (hQ.const_mul (C*α))).sub (hP.const_mul (C*α*R*N))
  have hAe : A ≤ᵐ[μ] H := by
    filter_upwards [actual_fixed_physical_local_coercivity_ae K c0 α C hc0 hα ψ p hψ hB hp hC1 hC2 hcap] with X hX
    change A X ≤ H X
    have he : A X = 3/4*T X+1/2*G X-C*α*frameRadiusCost X c0 α*P X-C*α*R*N*P X := by
      unfold A Q; ring
    rw [he]
    exact hX
  have hI := integral_mono_ae hA hH hAe
  have hiA : (∫ X, A X ∂μ) = 3/4*(∫ X, T X ∂μ)+1/2*(∫ X, G X ∂μ) -
      C*α*(∫ X, Q X ∂μ)-C*α*R*N*(∫ X, P X ∂μ) := by
    change (∫ X, (3/4*T X+1/2*G X-C*α*Q X-C*α*R*N*P X) ∂μ) = _
    calc
      _ = (∫ X, 3/4*T X+1/2*G X-C*α*Q X ∂μ) - (∫ X, C*α*R*N*P X ∂μ) :=
        integral_sub (((hT.const_mul (3/4)).add (hG.const_mul (1/2))).sub (hQ.const_mul (C*α))) (hP.const_mul (C*α*R*N))
      _ = ((∫ X, 3/4*T X+1/2*G X ∂μ) - (∫ X, C*α*Q X ∂μ)) - (∫ X, C*α*R*N*P X ∂μ) := by
        congr 1
        exact integral_sub ((hT.const_mul (3/4)).add (hG.const_mul (1/2))) (hQ.const_mul (C*α))
      _ = ((∫ X, 3/4*T X ∂μ)+(∫ X, 1/2*G X ∂μ) - (∫ X, C*α*Q X ∂μ)) -
          (∫ X, C*α*R*N*P X ∂μ) := by
        congr 2
        exact integral_add (hT.const_mul (3/4)) (hG.const_mul (1/2))
      _ = _ := by simp_rw [integral_const_mul]
  rw [hiA, show (∫ X, P X ∂μ) = 1 from hNorm, mul_one] at hI
  exact hI

end NeutralFrohlichFock
