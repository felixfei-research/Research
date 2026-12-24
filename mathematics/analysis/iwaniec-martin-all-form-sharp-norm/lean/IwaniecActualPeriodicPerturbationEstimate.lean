import IwaniecActualPeriodicSlackVariation
import IwaniecActualEvenAverageDeficit

/-! The literal variational estimate (2.5), with the actual periodic
exterior cutoff and actual even probability mean. It requires the
smooth representative of the mollified z and its scaled jet bound
as inputs; neither the weak derivative pairing nor the admissibility
of the two signed variations is assumed. The cutoff used is positive
on the open interior of its support, which suffices for contact. -/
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

theorem literal_periodic_slack_perturbation_estimate
    (B : d→U→L[ℝ]E) (a : E) (R ε t c L : ℝ)
    (hR : 0≤R) (hS : 0≤R-ε) (ht : 0<t) (hc : 0<c) (hL : 0≤L)
    (η ζ : H2 μ U) (z : H2 μ E)
    (hη : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) η=η)
    (hζ : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) ζ=ζ)
    (hz : z∈pointRadius μ R)
    (hZ : ∀ φ,⟪actualWeakTestValue φ,z⟫ =
      ⟪actualWeakTestValue φ,actualConstantL2 a⟫+
        ⟪actualWeakTestAdjoint (fun j=>(B j).adjoint) φ,ζ⟫)
    (hmin : ‖η-ζ‖=⨅ v : actualPeriodicConstraint (fun j=>(B j).adjoint) a R,‖η-(v:H2 μ U)‖)
    (ν : Measure (ActualTorus d)) [IsProbabilityMeasure ν]
    (heven : MeasurePreserving (fun y : ActualTorus d=>-y) ν ν)
    (hbound : ∀ᵐ y ∂ν,‖η-actualTorusShift y η‖≤L*t)
    (zs : ActualTorusC1Test d E) (hRep : torusContinuousL2 zs.value=actualPeriodicAverage ν z)
    (φ : ActualTorusC1Test d U)
    (hJet : ∀ q,‖(c*t) • actualExteriorContinuous B (actualSlackTest (R-ε) zs φ) q‖≤ε) :
    |⟪η-ζ,torusContinuousL2 (actualSlackTest (R-ε) zs φ).value⟫|≤(L^2/c)*t := by
  let A : d→E→L[ℝ]U := fun j=>(B j).adjoint
  let W := actualWeakTestAdjoint A
  let V := actualWeakTestValue («d»:=d) (E:=E)
  let P := weakGaugePi μ W
  let h := η-ζ
  let ζs := actualPeriodicAverage ν ζ
  let ψ : H2 μ U := torusContinuousL2 (actualSlackTest (R-ε) zs φ).value
  have hmem : ζ∈actualPeriodicConstraint A a R := ⟨hζ,z,hz,hZ⟩
  have hHs : ζs∈actualPeriodicConstraint A a R := actualPeriodicAverage_admissible A a R hR ν ζ hmem
  have hFixs : P ζs=ζs := hHs.1
  have hzS : torusContinuousL2 zs.value∈pointRadius μ R := by
    rw [hRep]
    exact actualPeriodicAverage_radius ν R z hz
  have hZS : ∀ f,⟪V f,torusContinuousL2 zs.value⟫=⟪V f,actualConstantL2 a⟫+⟪W f,ζs⟫ := by
    rw [hRep]
    exact actualPeriodicAverage_exterior A a R ν ζ z hζ hz hZ
  have hp := actual_slack_signed_periodic_variation B a R ε (c*t) hS zs φ ζs hFixs hzS hZS hJet
  change ζs+(c*t) • P ψ∈actualPeriodicConstraint A a R ∧
    ζs-(c*t) • P ψ∈actualPeriodicConstraint A a R at hp
  have hC : Convex ℝ (actualPeriodicConstraint («d»:=d) A a R) := literal_convex_weak_constraint μ _ _ _ _
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hC hmem).mp hmin
  have hplus := hvar _ hp.1
  have hminus := hvar _ hp.2
  have hF : P h=h := by dsimp [P,h]; rw [map_sub,hη,hζ]
  have hpair : ⟪h,P ψ⟫=⟪h,ψ⟫ := by
    rw [←weakGaugePi_selfadjoint μ W h ψ]
    change ⟪P h,ψ⟫=⟪h,ψ⟫
    rw [hF]
  change ⟪h,ζs+(c*t) • P ψ-ζ⟫≤0 at hplus
  change ⟪h,ζs-(c*t) • P ψ-ζ⟫≤0 at hminus
  rw [show ζs+(c*t) • P ψ-ζ=(ζs-ζ)+(c*t) • P ψ by abel,
    inner_add_right,real_inner_smul_right,hpair] at hplus
  rw [show ζs-(c*t) • P ψ-ζ=(ζs-ζ)-(c*t) • P ψ by abel,
    inner_sub_right,real_inner_smul_right,hpair] at hminus
  have hd := literal_periodic_even_average_deficit A a R hR η ζ hmem hmin ν heven (L*t)
    (mul_nonneg hL ht.le) hbound
  change 0≤⟪h,ζ-ζs⟫ ∧ ⟪h,ζ-ζs⟫≤(L*t)^2 at hd
  have hn : ⟪h,ζs-ζ⟫ = -⟪h,ζ-ζs⟫ := by rw [show ζs-ζ=-(ζ-ζs) by abel,inner_neg_right]
  rw [hn] at hplus hminus
  have hscale : 0<c*t := mul_pos hc ht
  have hl : |(c*t)*⟪h,ψ⟫|≤(L*t)^2 := abs_le.mpr ⟨by linarith only [hminus,hd.2],by linarith only [hplus,hd.2]⟩
  rw [abs_mul,abs_of_pos hscale] at hl
  change |⟪h,ψ⟫|≤(L^2/c)*t
  have hld : |⟪h,ψ⟫|≤(L*t)^2/(c*t) := (le_div_iff₀ hscale).2 (by nlinarith only [hl])
  rw [show (L*t)^2/(c*t)=(L^2/c)*t by field_simp [hc.ne',ht.ne'] <;> ring] at hld
  exact hld

#print axioms IwaniecMartin.literal_periodic_slack_perturbation_estimate
end IwaniecMartin

