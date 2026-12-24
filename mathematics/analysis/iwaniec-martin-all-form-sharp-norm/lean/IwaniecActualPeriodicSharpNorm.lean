import IwaniecActualConstrainedFields
import IwaniecActualBoundedPeriodicSharpUpper

/-! At zero mean the constrained field delivered by the actual
minimizer provides exactly the envelope competitor. The original
C¹ periodic exterior/coexterior potentials therefore satisfy the
sharp periodic inequality (3.7), without a separately assumed
projection, contact, angle, or div–curl pairing. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

theorem literal_periodic_envelope_competitor
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (φ ψ : ActualTorusC1Test d U) (R : ℝ) (hR : 0<R) :
    let X := actualExteriorContinuous B φ
    let Y := actualExteriorContinuous (fun j=>(B j).adjoint) ψ
    ∃ Z : ActualTorus d→U,Measurable Z ∧
      (∀ᵐ q ∂μ,‖Z q‖≤R) ∧ (∀ᵐ q ∂μ,‖Z q‖<R→Z q=X q) ∧
      (0≤∫ q,⟪Z q,X q-Z q⟫ ∂μ) ∧ ((∫ q,⟪Z q,Y q⟫ ∂μ)=0) := by
  let X := actualExteriorContinuous B φ
  let Y := actualExteriorContinuous (fun j=>(B j).adjoint) ψ
  let x := torusContinuousL2 X
  let y := torusContinuousL2 Y
  obtain ⟨z,hz,hContact,hAngle,hPair⟩ := actual_periodic_constrained_projection_fields B hCAR hExterior φ ψ R hR
  have hm := (Lp.aestronglyMeasurable z).aemeasurable
  let Z := hm.mk (z : ActualTorus d→U)
  have hZ : (z:ActualTorus d→U)=ᵐ[μ] Z := hm.ae_eq_mk
  have hx : (x:ActualTorus d→U)=ᵐ[μ] X := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ X
  have hy : (y:ActualTorus d→U)=ᵐ[μ] Y := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ Y
  have hsub := Lp.coeFn_sub x z
  have hRZ : ∀ᵐ q ∂μ,‖Z q‖≤R := by
    filter_upwards [hz,hZ] with q hq he
    change ‖z q‖≤R at hq
    exact he ▸ hq
  have hC : ∀ᵐ q ∂μ,‖Z q‖<R→Z q=X q := by
    filter_upwards [hContact,hZ,hx,hsub] with q hc hq hX hs
    intro hslack
    change ‖z q‖<R→(x-z) q=0 at hc
    have hd := hc (by rwa [hq])
    have hT : (x-z) q=x q-z q := hs
    rw [hT,hq,hX] at hd
    exact (sub_eq_zero.mp hd).symm
  have hA : (∫ q,⟪Z q,X q-Z q⟫ ∂μ)=⟪z,x-z⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hZ,hx,hsub] with q hq hx hs
    change ⟪Z q,X q-Z q⟫=⟪z q,(x-z) q⟫
    rw [hs,hq,Pi.sub_apply,hx,hq]
  have hP : (∫ q,⟪Z q,Y q⟫ ∂μ)=⟪z,y⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hZ,hy] with q hq hy
    change ⟪Z q,Y q⟫=⟪z q,y q⟫
    rw [hq,hy]
  exact ⟨Z,hm.measurable_mk,hRZ,hC,hA ▸ hAngle,hP.trans hPair⟩

theorem literal_periodic_sharp_norm_from_actual_primitives
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (φ ψ : ActualTorusC1Test d U) (p : ℝ) (hp : 2<p) :
    let X := actualExteriorContinuous B φ
    let Y := actualExteriorContinuous (fun j=>(B j).adjoint) ψ
    (∫ q,‖X q+Y q‖^p ∂μ)^(1/p) ≤
      (p-1)*(∫ q,‖X q-Y q‖^p ∂μ)^(1/p) := by
  let X := actualExteriorContinuous B φ
  let Y := actualExteriorContinuous (fun j=>(B j).adjoint) ψ
  let M := ‖X‖+‖Y‖
  have hM : 0≤M := by positivity
  have hX : Integrable X μ := X.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hY : Integrable Y μ := Y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMean : (∫ q,X q+Y q ∂μ)=0 := by
    rw [integral_add hX hY,actual_periodic_exterior_zero_mean,actual_periodic_exterior_zero_mean,add_zero]
  have hCap (q : ActualTorus d) : u (X q) (Y q)≤M := by
    have h1 := norm_add_le (X q) (Y q)
    have h2 := norm_sub_le (X q) (Y q)
    have h3 := ContinuousMap.norm_coe_le_norm X q
    have h4 := ContinuousMap.norm_coe_le_norm Y q
    dsimp [u,s,t,M]
    linarith only [h1,h2,h3,h4]
  have hD : (∫ q,D (X q) (Y q) ∂μ)=0 := by
    have h := actual_periodic_primitive_divcurl B hExterior φ ψ
    rw [actualContinuousL2_inner] at h
    exact h
  exact literal_bounded_periodic_sharp_upper μ p M hp hM X Y X.continuous.measurable Y.continuous.measurable hMean hCap hD
    (fun R hR=>literal_periodic_envelope_competitor B hCAR hExterior φ ψ R hR)

#print axioms IwaniecMartin.literal_periodic_envelope_competitor
#print axioms IwaniecMartin.literal_periodic_sharp_norm_from_actual_primitives
end IwaniecMartin
