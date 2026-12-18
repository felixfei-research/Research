import GWNoACMain

open scoped ENNReal BigOperators
open Set MeasureTheory Finset Function
noncomputable section
namespace GWNoAC

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Explicit inputs for the physical cavity law and the hyperbolic analysis.
This structure does not include the reality of the law or lack of a.c. spectrum. -/
structure BoundarySmoothing (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (κ C q c s E : ℝ) (D δ : Measure ℝ) (ν : Measure ℂ) where
  nonnegative : ∀ᵐ z ∂ν, 0≤z.im
  schurLaw : ν=cavityMixture (c*s) E D ν
  labels : D = ENNReal.ofReal (zeroFinite (c*(1-s))) • Measure.dirac 0 +
      ENNReal.ofReal (singletonFinite (c*(1-s))) • Measure.dirac (-1/E) +
      ENNReal.ofReal (1-zeroFinite (c*(1-s))-singletonFinite (c*(1-s))) • δ
  kernel : ℂ → G
  measurableKernel : StronglyMeasurable kernel
  constant : ℝ
  kernelBound : ∀ z, ‖kernel z‖≤constant
  nonzero : (∀ᵐ z ∂ν,0<z.im) → smooth kernel ν ≠ 0
  convolution : ∀ j≥2, ‖smooth kernel (jSumLaw ν j)‖≤C*(j:ℝ)^q*‖smooth kernel ν‖
  operators : ℝ → G ≃ₗᵢ[ℝ] G
  measurableOps : ∀ x,StronglyMeasurable (fun d => operators d x)
  U : G ≃ₗᵢ[ℝ] G
  H : G ≃ₗᵢ[ℝ] G
  equivariance : ∀ d z, kernel (mobius (E+d) z) = operators d (kernel z)
  zeroOp : operators 0=U
  singletonOp : ∀ x, operators (-1/E) x=U (H x)
  n : ℕ
  smallOrLarge : n=1∨n=3
  relativeGap : ∀ v, κ*‖v‖^2≤‖v-H v‖^2+‖U^[n] v-H (U^[n] v)‖^2

theorem no_ac_from_poisson_boundary {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Measure ℝ) [SigmaFinite V]
    (κ C q : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) (hC : 0≤C) (hq : 0≤q) :
    ∃ ε>0, ∀ c s : ℝ, 1<c → c<1+ε → 0<s → s≤1 → s=1-Real.exp (-(c*s)) →
    ∀
    (k : Ω → List ℕ → ℕ) (hm : ∀ p, Measurable (fun ω => k ω p))
    (infinite : List ℕ → Set Ω) (mi : ∀ p, MeasurableSet (infinite p))
    (front back diag : ℝ → Ω → List ℕ → ℂ)
    (mF : ∀ E p, Measurable (fun ω => front E ω p))
    (mDiag : ∀ p, Measurable (fun y : Prod ℝ Ω => diag y.1 y.2 p))
    (ν : ℝ → Measure ℂ) (vProb : ∀ E, IsProbabilityMeasure (ν E))
    (D δ : ℝ → Measure ℝ) (dProb : ∀ E, IsProbabilityMeasure (D E))
    (δProb : ∀ E, IsProbabilityMeasure (δ E))
    (geo : ∀ᵐ E ∂V, Nonempty (BoundarySmoothing G κ C q c s E (D E) (δ E) (ν E)))
    (hEnergy : ∀ᵐ E ∂V,
      (∀ p, Measure.map (fun ω => front E ω p) (P.restrict (infinite p)) = P (infinite p) • ν E) ∧
      (∀ᵐ ω ∂P, (∀ p, existsVertex (k ω) p → ω ∉ infinite p → (front E ω p).im=0) ∧
        (∀ p i, existsVertex (k ω) p → i < k ω p →
           (((E:ℂ)+parentContribution (back E ω) p)+∑ j ∈ (range (k ω p)).erase i,front E ω (p++[j])) *
             back E ω (p++[i]) = -1) ∧
        (∀ p, existsVertex (k ω) p →
           (((E:ℂ)+parentContribution (back E ω) p)+∑ j ∈ range (k ω p),front E ω (p++[j])) *
             diag E ω p = -1)))
    (projection : Ω → F →L[ℂ] F) (basisVec : Ω → List ℕ → F)
    (denseBasis : ∀ᵐ ω ∂P, Dense (↑(Submodule.span ℂ {v | ∃ p, existsVertex (k ω) p ∧ basisVec ω p=v}) : Set F))
    (density : ℝ → Ω → List ℕ → ℝ≥0∞)
    (spectralMass : ∀ᵐ ω ∂P, ∀ p, existsVertex (k ω) p →
      ‖projection ω (basisVec ω p)‖^2 = (∫⁻ E, density E ω p ∂V).toReal)
    (spectralDensity : ∀ᵐ ω ∂P, ∀ p, existsVertex (k ω) p →
      ∀ᵐ E ∂V, density E ω p = ENNReal.ofReal ((diag E ω p).im/Real.pi)),
    (∀ᵐ ω ∂P, projection ω = 0) ∧
    (∀ A : Set Ω, ∀ᵐ ω ∂P.restrict A, projection ω = 0) := by
  obtain ⟨ε,hε,hMain⟩ := probability_cavity_real_near_critical (F:=G) κ C q hκ hκ1 hC hq
  refine ⟨ε,hε,?_⟩
  intro c s hc hcε hs hs1 hf k hm infinite mi front back diag mF mDiag ν vProb D δ dProb δProb geo
    hEnergy projection basisVec denseBasis density spectralMass spectralDensity
  have hLaw : ∀ᵐ E ∂V, (∀ᵐ z ∂ν E,z.im=0) := by
    filter_upwards [geo] with E hS
    obtain ⟨S⟩ := hS
    letI := vProb E
    letI := dProb E
    letI := δProb E
    exact hMain c s E hc hcε hs hs1 hf (D E) (δ E) (ν E) S.nonnegative S.schurLaw S.labels
      S.kernel S.measurableKernel S.constant S.kernelBound S.nonzero S.convolution
      S.operators S.measurableOps S.U S.H S.equivariance S.zeroOp S.singletonOp S.n S.smallOrLarge S.relativeGap
  have hResult := transfer_diagonal_ac P V k hm infinite mi front back diag mF mDiag ν
    (Filter.Eventually.and hLaw hEnergy) projection basisVec denseBasis density spectralMass spectralDensity
  exact ⟨hResult,fun A => ae_restrict_of_ae hResult⟩

#print axioms no_ac_from_poisson_boundary
end GWNoAC
