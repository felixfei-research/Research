import IwaniecActualPeriodicIBP
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual exterior derivative of the C¹ cutoff potential has the
literal weak pairing, by the periodic FTC-based integration by parts.
The derivative maps may in particular be the exterior multiplication
operators, with their real Hilbert adjoints; no weak dψ identity is an
extra premise for the two signed variations. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem actualContinuousL2_inner (f g : C(ActualTorus d,E)) :
    ⟪torusContinuousL2 f,torusContinuousL2 g⟫=∫ q,⟪f q,g q⟫ ∂μ := by
  rw [L2.inner_def]
  have hf : (torusContinuousL2 f : ActualTorus d→E)=ᵐ[μ] f := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f
  have hg : (torusContinuousL2 g : ActualTorus d→E)=ᵐ[μ] g := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ g
  apply integral_congr_ae
  filter_upwards [hf,hg] with q h1 h2
  rw [h1,h2]

def actualExteriorContinuous (B : d→U→L[ℝ]E) (ψ : ActualTorusC1Test d U) :
    C(ActualTorus d,E) :=
  ⟨fun q=>∑ j,B j (ψ.jet j q),continuous_finset_sum _ (fun j _=>(B j).continuous.comp (ψ.jet j).continuous)⟩

theorem actual_periodic_exterior_pairing (B : d→U→L[ℝ]E)
    (ψ : ActualTorusC1Test d U) (φ : ActualTorusC1Test d E) :
    ⟪actualWeakTestValue φ,torusContinuousL2 (actualExteriorContinuous B ψ)⟫=
      ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) φ,torusContinuousL2 ψ.value⟫ := by
  unfold actualWeakTestValue actualWeakTestAdjoint
  rw [actualContinuousL2_inner,actualContinuousL2_inner]
  change (∫ q,⟪φ.value q,∑ j,B j (ψ.jet j q)⟫ ∂μ)=
    ∫ q,⟪-∑ j,(B j).adjoint (φ.jet j q),ψ.value q⟫ ∂μ
  simp only [inner_sum,inner_neg_left,sum_inner]
  simp_rw [←ContinuousLinearMap.adjoint_inner_left]
  have h1 (j : d) : Integrable (fun q=>⟪(B j).adjoint (φ.value q),ψ.jet j q⟫) μ :=
    (((B j).adjoint.continuous.comp φ.value.continuous).inner (ψ.jet j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 (j : d) : Integrable (fun q=>⟪(B j).adjoint (φ.jet j q),ψ.value q⟫) μ :=
    (((B j).adjoint.continuous.comp (φ.jet j).continuous).inner ψ.value.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum _ (fun j _=>h1 j),integral_neg,integral_finset_sum _ (fun j _=>h2 j)]
  rw [←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _=>actual_periodic_IBP_coordinate (B j).adjoint φ ψ j)

theorem actual_slack_signed_periodic_variation (B : d→U→L[ℝ]E) (a : E) (R ε s : ℝ)
    (hS : 0≤R-ε) (z : ActualTorusC1Test d E) (φ : ActualTorusC1Test d U)
    (ζ : H2 μ U)
    (hζ : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) ζ=ζ)
    (hz : torusContinuousL2 z.value∈pointRadius μ R)
    (hZ : ∀ f,⟪actualWeakTestValue f,torusContinuousL2 z.value⟫=
      ⟪actualWeakTestValue f,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) f,ζ⟫)
    (hbound : ∀ q,‖s • actualExteriorContinuous B (actualSlackTest (R-ε) z φ) q‖≤ε) :
    let ψ := torusContinuousL2 (actualSlackTest (R-ε) z φ).value
    let P := weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint))
    ζ+s • P ψ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R ∧
      ζ-s • P ψ∈actualPeriodicConstraint (fun j=>(B j).adjoint) a R := by
  dsimp only
  let q := actualSlackTest (R-ε) z φ
  let f := actualExteriorContinuous B q
  let w : H2 μ E := torusContinuousL2 f
  let ψ : H2 μ U := torusContinuousL2 q.value
  have hw : ∀ᵐ x ∂μ,‖(s • w) x‖≤ε := by
    have hwRep : (w:ActualTorus d→E)=ᵐ[μ] f := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f
    filter_upwards [hwRep,Lp.coeFn_smul s w] with x hx hy
    change (s • w) x=s • w x at hy
    rw [hy,hx]
    exact hbound x
  have hslack : ∀ᵐ x ∂μ,(s • w) x≠0→‖(torusContinuousL2 z.value) x‖≤R-ε := by
    have hwRep : (w:ActualTorus d→E)=ᵐ[μ] f := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f
    have hzRep : (torusContinuousL2 z.value : ActualTorus d→E)=ᵐ[μ] z.value := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ z.value
    filter_upwards [hwRep,Lp.coeFn_smul s w,hzRep] with x hx hy hz'
    change (s • w) x=s • w x at hy
    rw [hy,hx,hz']
    intro hnon
    apply le_of_not_gt
    intro hgt
    have h0 := (actualSlackTest_zero_outside (R-ε) hS z φ x hgt.le).2
    have hf0 : f x=0 := by
      change (∑ j,B j (q.jet j x))=0
      simp only [q,h0,map_zero,Finset.sum_const_zero]
    exact hnon (by rw [hf0,smul_zero])
  have hW : ∀ f',⟪actualWeakTestValue f',s • w⟫=
    ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) f',s • ψ⟫ := by
    intro f'
    rw [real_inner_smul_right,real_inner_smul_right,actual_periodic_exterior_pairing]
  have hp := literal_projected_two_sign_admissibility μ
    (actualWeakTestAdjoint (fun j=>(B j).adjoint)) actualWeakTestValue (actualConstantL2 a) R ε ζ (s • ψ)
    (torusContinuousL2 z.value) (s • w) hζ hz hZ hW hw hslack
  rw [map_smul] at hp
  exact hp

#print axioms IwaniecMartin.actualContinuousL2_inner
#print axioms IwaniecMartin.actual_periodic_exterior_pairing
#print axioms IwaniecMartin.actual_slack_signed_periodic_variation
end IwaniecMartin

