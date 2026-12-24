import LiebActualPhysicalLatticeFillerMain

/-! Choose the same actual AC marginal and weak derivative for every
physical root, including its explicit a.e. identities with the
Hilbert-fibre marginal. These extra identities make the positive
mass Harriman map canonical in the strong topology. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "Z" => (Fin d→ℝ)
theorem actual_positive_root_Harriman_canonical_data (F : ActualPhysicalRootApprox d)
    (hm : 0<∫ x,(F.f x)^2) :
    ∃ H : ActualHarrimanPhysicalInput d,
      H.f=F.f ∧ H.df=F.df ∧ H.m=(∫ x,(F.f x)^2) ∧
      (∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2) ∧
      ((∫ t,(H.da t)^2)≤∫ x,(F.df 0 x)^2) ∧
      H.a=ᵐ[volume] (actualPhysicalRootProjectedField F).rootDensity ∧
      H.da=(actualPhysicalRootProjectedField F).rootDensityJet := by
  let G := actualPhysicalRootProjectedField F
  let e := actualCartesianHeadTail d
  have hp := (actual_cartesian_head_tail_measure d).symm e
  obtain ⟨a,hNonneg,hCont,ha,hd,hAe,hAC,hMass,hEner⟩ :=
    actual_Hilbert_coordinate_field_marginal_AC (volume : Measure Z) G
  let m := ∫ x,(F.f x)^2
  have hMass' : (∫ t,(a t)^2)=m := by
    have h := hp.integral_comp e.symm.measurableEmbedding (fun x=>(F.f x)^2)
    rw [hMass]
    simpa only [G,actualPhysicalRootProjectedField,Real.norm_eq_abs,sq_abs] using h
  let H : ActualHarrimanPhysicalInput d := {
    a := a
    da := G.rootDensityJet
    m := m
    f := F.f
    df := F.df
    approx := F.approx
    approxJet := F.approxJet
    posMass := hm
    aMem := ha
    daMem := hd
    aAC := hAC
    aMass := hMass'
    fMass := rfl
    fMeasure := F.fMeasure
    dfMeasure := F.dfMeasure
    fMem := F.fMem
    dfMem := F.dfMem
    approxContinuous := F.approxContinuous
    approxJetContinuous := F.approxJetContinuous
    approxCompact := F.approxCompact
    approxJetCompact := F.approxJetCompact
    approxDerivative := F.approxDerivative
    approxStrong := F.approxStrong
    approxJetStrong := F.approxJetStrong }
  refine ⟨H,rfl,rfl,rfl,?_,?_,hAe,rfl⟩
  · filter_upwards [hAe] with t ht
    change (∫ y : Z,(F.f ((0:Fin (d+1)).insertNth t y))^2)=(a t)^2
    rw [ht,ActualHilbertCoordinateSobolevField.rootDensity]
    rw [Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]
    simp only [G,actualPhysicalRootProjectedField,Function.comp_apply,Real.norm_eq_abs,sq_abs]
    apply integral_congr_ae
    filter_upwards [] with y
    congr 2
  · change (∫ t,(G.rootDensityJet t)^2)≤_
    have hEq : (∫ p,‖G.jet p‖^2 ∂(volume : Measure ℝ).prod (volume : Measure Z))=∫ x,(F.df 0 x)^2 := by
      have h := hp.integral_comp e.symm.measurableEmbedding (fun x=>(F.df 0 x)^2)
      simpa only [G,actualPhysicalRootProjectedField,Real.norm_eq_abs,sq_abs] using h
    exact hEner.trans_eq hEq


def actualCanonicalHarrimanInput (F : ActualPhysicalRootApprox d) (hm : 0<∫ x,(F.f x)^2) :
    ActualHarrimanPhysicalInput d := Classical.choose (actual_positive_root_Harriman_canonical_data F hm)

theorem actual_canonical_Harriman_input_spec (F : ActualPhysicalRootApprox d) (hm : 0<∫ x,(F.f x)^2) :
    let H := actualCanonicalHarrimanInput F hm
    H.f=F.f ∧ H.df=F.df ∧ H.m=(∫ x,(F.f x)^2) ∧
      (∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2) ∧
      ((∫ t,(H.da t)^2)≤∫ x,(F.df 0 x)^2) ∧
      H.a=ᵐ[volume] (actualPhysicalRootProjectedField F).rootDensity ∧
      H.da=(actualPhysicalRootProjectedField F).rootDensityJet :=
  Classical.choose_spec (actual_positive_root_Harriman_canonical_data F hm)

theorem actual_canonical_Harriman_marginal_strong
    (F : ℕ→ActualPhysicalRootApprox d) (F0 : ActualPhysicalRootApprox d)
    (hm : ∀ n,0<∫ x,((F n).f x)^2) (hm0 : 0<∫ x,(F0.f x)^2)
    (hS : Tendsto (fun n=>∫ x,((F n).f x-F0.f x)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ x,((F n).df 0 x-F0.df 0 x)^2) atTop (𝓝 0)) :
    let H n := actualCanonicalHarrimanInput (F n) (hm n)
    let H0 := actualCanonicalHarrimanInput F0 hm0
    Tendsto (fun n=>∫ t,((H n).a t-H0.a t)^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t,((H n).da t-H0.da t)^2) atTop (𝓝 0) := by
  let G n := actualPhysicalRootProjectedField (F n)
  let G0 := actualPhysicalRootProjectedField F0
  let H n := actualCanonicalHarrimanInput (F n) (hm n)
  let H0 := actualCanonicalHarrimanInput F0 hm0
  let e := actualCartesianHeadTail d
  have hp := (actual_cartesian_head_tail_measure d).symm e
  have hSG : Tendsto (fun n=>∫ z,‖(G n).value z-G0.value z‖^2 ∂(volume : Measure ℝ).prod (volume : Measure Z)) atTop (𝓝 0) := by
    apply hS.congr'
    filter_upwards [] with n
    have h := hp.integral_comp e.symm.measurableEmbedding (fun x=>((F n).f x-F0.f x)^2)
    simpa only [G,G0,actualPhysicalRootProjectedField,Function.comp_apply,Real.norm_eq_abs,sq_abs] using h.symm
  have hDG : Tendsto (fun n=>∫ z,‖(G n).jet z-G0.jet z‖^2 ∂(volume : Measure ℝ).prod (volume : Measure Z)) atTop (𝓝 0) := by
    apply hSd.congr'
    filter_upwards [] with n
    have h := hp.integral_comp e.symm.measurableEmbedding (fun x=>((F n).df 0 x-F0.df 0 x)^2)
    simpa only [G,G0,actualPhysicalRootProjectedField,Function.comp_apply,Real.norm_eq_abs,sq_abs] using h.symm
  have hG := actual_Hilbert_coordinate_marginal_strong (volume : Measure Z) G G0 hSG hDG
  have hs n := actual_canonical_Harriman_input_spec (F n) (hm n)
  have hs0 := actual_canonical_Harriman_input_spec F0 hm0
  refine ⟨?_,?_⟩
  · apply hG.1.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [((hs n).2.2.2.2.2.1),hs0.2.2.2.2.2.1] with t ht ht0
    change ((G n).rootDensity t-G0.rootDensity t)^2=((H n).a t-H0.a t)^2
    rw [ht,ht0]
  · apply hG.2.congr'
    filter_upwards [] with n
    change (∫ t,((G n).rootDensityJet t-G0.rootDensityJet t)^2)=(∫ t,((H n).da t-H0.da t)^2)
    rw [(hs n).2.2.2.2.2.2,hs0.2.2.2.2.2.2]

#print axioms actual_positive_root_Harriman_canonical_data
#print axioms actualCanonicalHarrimanInput
#print axioms actual_canonical_Harriman_input_spec
#print axioms actual_canonical_Harriman_marginal_strong
end LiebFiniteSpinSewing
