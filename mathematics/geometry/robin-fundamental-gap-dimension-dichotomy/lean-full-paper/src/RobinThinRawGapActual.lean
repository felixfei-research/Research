import RobinThinPhysicalTail
import RobinThinGroundEven
import RobinThinOddGapLimit
import RobinThinGroundTrialUpper
import RobinThinActualTransverse
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
theorem thin_raw_gap_actual (k : ℕ) {D β : ℝ} (hD : 0<D) (hβ : 0<β) :
    ∃ B C : ℝ,0<B ∧ 0≤C ∧ ∀ ε b (hε : 0<ε), ε≤1→β/2≤b→b≤2*β→ε*b≤B→
      8*C*ε≤β*pressureGap k→tailBound k D β C ε≤1/2→
      let K:=thinPhysicalCentered k D ε hD hε
      0≤robinEigenvalue K b 1-robinEigenvalue K b 0 ∧
      robinEigenvalue K b 1-robinEigenvalue K b 0≤2*(8/D)^2*tailBound k D β C ε := by
  obtain ⟨B,C₀,hB,hC₀,hT⟩:=thin_actual_transverse_form k
  obtain ⟨C₁,hC₁,hU⟩:=thin_ground_trial_upper k hD hβ
  let C:=max C₁ (C₀*(2*β)^2)
  refine ⟨B,C,hB,hC₁.trans (le_max_left _ _),?_⟩
  intro ε b hε he1 hbl hbu hB' hSmall hTail
  let K:=thinPhysicalCentered k D ε hD hε
  have hb : 0≤b := (by positivity : 0≤β/2).trans hbl
  obtain ⟨u,hN,hu,heven⟩:=thin_normalized_even_ground k hD hε hb
  have hCC : C₀*b^2≤C := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbu 2) hC₀).trans (le_max_right _ _)
  have hUpper : robinEigenvalue K b 0≤b/ε*RobinGap.ratio (k+2) (3/40)+C :=
    (hU ε b hε he1 hb hbu).trans (add_le_add_left (le_max_left _ _) _)
  have hMass:=thin_physical_tail k hD hβ (hC₁.trans (le_max_left _ _)) hε he1 hbl hbu hCC hUpper hSmall
    (hT D ε b hD hε hb hB') u hu hN
  have hGap:=thin_odd_gap_limit k hD hε hb u hN hu heven
  let μ:=BulkMeasure K.region.carrier
  let ψ:=H1Mass K.region u
  let A:=thinOddApprox k D ε hD hε
  have hψ := (Lp.memLp ψ).integrable_sq
  have hm : ∫ z,ψ z^2 ∂μ=1 := by
    rw [←EndoConnected.endo_Lp_norm_sq]
    change ‖H1Mass K.region u‖^2=1
    have hN' : ‖H1Mass K.region u‖=1:=hN
    rw [hN',one_pow]
  have hx := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous.measurable
  have hi : Integrable (fun z=>(oddCut D (z 0)*ψ z)^2) μ := by
    have H:=weighted_square_integrable μ ψ (a:=fun z=>oddCut D (z 0)) (V:=fun _=>1)
      (A.measurable.comp hx).aestronglyMeasurable aestronglyMeasurable_const A.nonneg zero_le_one
      (ae_of_all _ fun z=>A.boundLim (z 0)) (ae_of_all _ fun z=>by norm_num)
    simpa using H
  have hj : Integrable (fun z=>(oddCutSlope D (z 0)*ψ z)^2) μ := by
    have H:=weighted_square_integrable μ ψ (a:=fun z=>oddCutSlope D (z 0)) (V:=fun _=>1)
      (A.derivMeasurable.comp hx).aestronglyMeasurable aestronglyMeasurable_const A.nonneg zero_le_one
      A.derivBoundLim (ae_of_all _ fun z=>by norm_num)
    simpa using H
  have hlo:=oddCut_trial_mass μ hD hx hψ hm hi
  have hhi:=oddCut_deriv_energy μ hx hD hψ hj
  let G:=robinEigenvalue K b 1-robinEigenvalue K b 0
  have hG : 0≤G := sub_nonneg.mpr (robin_first_le_second K hb)
  change 0≤G ∧ G≤_
  refine ⟨hG,?_⟩
  have hl : 1/2≤∫ z,(oddCut D (z 0)*ψ z)^2 ∂μ := by
    change 1-(∫ z in {z | |z 0|≤D/8},ψ z^2 ∂μ)≤_ at hlo
    change (∫ z in {z | |z 0|≤D/8},ψ z^2 ∂μ)≤tailBound k D β C ε at hMass
    change 1-(∫ z in {z | |z 0|≤D/8},ψ z^2 ∂μ)≤∫ z,(oddCut D (z 0)*ψ z)^2 ∂μ at hlo
    linarith
  have hmul:=mul_le_mul_of_nonneg_left hl hG
  have hfinal:=hGap.trans (hhi.trans (mul_le_mul_of_nonneg_left hMass (sq_nonneg _)))
  linarith only [hmul,hfinal]
#print axioms thin_raw_gap_actual
end RobinFull
