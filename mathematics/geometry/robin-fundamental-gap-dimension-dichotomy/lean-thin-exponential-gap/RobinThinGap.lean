import RobinOddTrial
import RobinThinDerivatives

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

noncomputable def pressureGap (k : ℕ) : ℝ :=
  RobinGap.ratio (k+2) (1/20)-RobinGap.ratio (k+2) (3/40)

noncomputable def barrierDepth (k : ℕ) (β : ℝ) : ℝ := β*pressureGap k/4

noncomputable def exteriorDrop (k : ℕ) (β C : ℝ) : ℝ :=
  2*β*(RobinGap.ratio (k+2) (3/40)-RobinGap.ratio (k+2) (1/10))+2*C

noncomputable def wallRate (k : ℕ) (β : ℝ) : ℝ := Real.sqrt (barrierDepth k β)/2

noncomputable def tailBound (k : ℕ) (D β C ε : ℝ) : ℝ :=
  (2*exteriorDrop k β C/barrierDepth k β) *
    Real.exp (-wallRate k β*D/(4*Real.sqrt ε))

structure ThinRobinFormInputs (k : ℕ) (D β C ε b E₁ E₂ : ℝ)
    (σ : Measure (ThinPoint k)) (ψ traceψ gx gy : ThinPoint k→ℝ) : Prop where
  normalized : (∫ z, (ψ z)^2 ∂domainMeasure k D ε)=1
  groundSquare : Integrable (fun z => (ψ z)^2) (domainMeasure k D ε)
  even : ∀ᵐ z ∂domainMeasure k D ε, ψ (axialReflection k z)=ψ z
  wallTest : RobinWeightAdmissible (domainMeasure k D ε) σ b E₁ ψ traceψ gx gy
    (wall D (wallRate k β) ε ∘ Prod.fst) (wallSlope D (wallRate k β) ε ∘ Prod.fst)
  oddTest : RobinWeightAdmissible (domainMeasure k D ε) σ b E₁ ψ traceψ gx gy
    (oddCut D ∘ Prod.fst) (oddCutSlope D ∘ Prod.fst)
  wallPotentialIntegrable : Integrable (fun z =>
    transversePotential (k+2) D b ε C z.1*(wall D (wallRate k β) ε z.1*ψ z)^2) (domainMeasure k D ε)
  transverseAndCoarea : ∃ sliceSpectrum : ℝ→ℝ,
    (∀ᵐ z ∂domainMeasure k D ε, transversePotential (k+2) D b ε C z.1≤sliceSpectrum z.1) ∧
    Integrable (fun z => (wall D (wallRate k β) ε z.1*gx z+
       wallSlope D (wallRate k β) ε z.1*ψ z)^2+
       sliceSpectrum z.1*(wall D (wallRate k β) ε z.1*ψ z)^2) (domainMeasure k D ε) ∧
    (∫ z, (wall D (wallRate k β) ε z.1*gx z+wallSlope D (wallRate k β) ε z.1*ψ z)^2+
       sliceSpectrum z.1*(wall D (wallRate k β) ε z.1*ψ z)^2 ∂domainMeasure k D ε) ≤
         robinWeightedForm (domainMeasure k D ε) σ b ψ traceψ gx gy
            (wall D (wallRate k β) ε ∘ Prod.fst) (wallSlope D (wallRate k β) ε ∘ Prod.fst)
  transverseConstantTrial : ∃ quotient : ℝ,
    E₁≤quotient ∧ quotient≤(b/ε)*RobinGap.ratio (k+2) (3/40)+C
  eigenOrder : E₁≤E₂
  oddMinMax : (∫ z,oddCut D z.1*(ψ z)^2 ∂domainMeasure k D ε)=0 →
    0<robinSquareMass (domainMeasure k D ε) ψ (oddCut D ∘ Prod.fst) →
    E₂*robinSquareMass (domainMeasure k D ε) ψ (oddCut D ∘ Prod.fst) ≤
      robinWeightedForm (domainMeasure k D ε) σ b ψ traceψ gx gy
        (oddCut D ∘ Prod.fst) (oddCutSlope D ∘ Prod.fst)

theorem pressureGap_pos k : 0<pressureGap k := raw_pressure_step _

theorem thin_domain_agmon_gap (k : ℕ) {D β C ε b E₁ E₂ : ℝ}
    (hD : 0<D) (hβ : 0<β) (hC : 0≤C) (hε : 0<ε) (hε₁ : ε≤1)
    (hβb : β/2≤b) (hbβ : b≤2*β)
    (hSmall : 8*C*ε≤β*pressureGap k)
    (hTail : tailBound k D β C ε≤1/2)
    {σ : Measure (ThinPoint k)} {ψ traceψ gx gy : ThinPoint k→ℝ}
    (h : ThinRobinFormInputs k D β C ε b E₁ E₂ σ ψ traceψ gx gy) :
    0≤E₂-E₁ ∧ E₂-E₁≤2*(8/D)^2*tailBound k D β C ε := by
  let μ := domainMeasure k D ε
  let κ := wallRate k β
  let V (z : ThinPoint k) := transversePotential (k+2) D b ε C z.1
  let c := barrierDepth k β
  let B := exteriorDrop k β C
  have hc : 0<c := by dsimp [c,barrierDepth]; have := pressureGap_pos k; positivity
  have hκ : 0<κ := by dsimp [κ,wallRate]; change 0<Real.sqrt c/2; positivity
  have hκc : κ^2≤c/2 := by
    change (Real.sqrt c/2)^2≤c/2
    rw [div_pow,Real.sq_sqrt hc.le]
    linarith
  have hB : 0≤B := by
    have hP : RobinGap.ratio (k+2) (1/10)≤RobinGap.ratio (k+2) (3/40) :=
      (RobinGap.ratio_strictAntiOn _).antitoneOn (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by norm_num)
    dsimp [B,exteriorDrop]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hP)) (by positivity)
  obtain ⟨q,hEq,hq⟩ := h.transverseConstantTrial
  have hUpper := hEq.trans hq
  obtain ⟨slice,hSlice,hSliceInt,hCoarea⟩ := h.transverseAndCoarea
  have hL := integral_mono_ae h.wallPotentialIntegrable hSliceInt (by
    filter_upwards [hSlice] with z hz
    exact (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans
      (le_add_of_nonneg_left (sq_nonneg _)))
  have hAgmon := robin_shifted_transverse_weak h.wallTest h.wallPotentialIntegrable (hL.trans hCoarea)
  have hVI : Integrable (fun z => (V z-E₁)*(wall D κ ε z.1*ψ z)^2) μ := by
    convert h.wallPotentialIntegrable.sub (h.wallTest.mass.const_mul E₁) using 1
    funext z
    simp only [V,κ,Function.comp_apply,Pi.sub_apply,sub_mul]
  have hbar : ∀ᵐ z ∂μ, |z.1|<D/4 → c/ε≤V z-E₁ :=
    Filter.Eventually.of_forall fun z hz => by
      have hh := raw_transverse_barrier hD hβ hβb hε hC hUpper hSmall hz.le
      simpa only [c,barrierDepth,pressureGap,V,div_div] using hh
  have hfloor : ∀ᵐ z ∂μ, -B/ε≤V z-E₁ := by
    filter_upwards [ae_restrict_mem (thinCutCube_isOpen k D ε).measurableSet] with z hz
    exact raw_transverse_floor hD hβ hβb hbβ hε hε₁ hC hUpper hz.1.le
  have hTailMass := actual_agmon_barrier_mass μ hD hκ hε hc hB hκc measurable_fst
    h.groundSquare h.normalized h.wallTest.mass h.wallTest.defect hVI hbar hfloor hAgmon
  have hT₁ : (∫ z in {z : ThinPoint k | |z.1|≤D/8},(ψ z)^2 ∂μ) ≤ tailBound k D β C ε := hTailMass
  have hNorm := oddCut_trial_mass μ hD measurable_fst h.groundSquare h.normalized h.oddTest.mass
  have hN : 1/2≤robinSquareMass μ ψ (oddCut D ∘ Prod.fst) := by linarith only [hNorm,hT₁,hTail]
  have hRayleigh := h.oddMinMax (thin_odd_trial_orthogonal h.even) (by linarith : 0<robinSquareMass μ ψ (oddCut D ∘ Prod.fst))
  have hCut := robin_weighted_ground_identity h.oddTest
  have hC' := oddCut_deriv_energy μ measurable_fst hD h.groundSquare h.oddTest.defect
  have hDer := hC'.trans (mul_le_mul_of_nonneg_left hT₁ (sq_nonneg (8/D)))
  have hbound : (E₂-E₁)*robinSquareMass μ ψ (oddCut D ∘ Prod.fst)≤(8/D)^2*tailBound k D β C ε := by
    have H := sub_le_sub_right hRayleigh (E₁*robinSquareMass μ ψ (oddCut D ∘ Prod.fst))
    rw [← sub_mul] at H
    exact H.trans (hCut.le.trans hDer)
  have hNZ := sub_nonneg.mpr h.eigenOrder
  have hLast := mul_le_mul_of_nonneg_left hN hNZ
  exact ⟨hNZ,by linarith only [hbound,hLast]⟩

end RobinThin
