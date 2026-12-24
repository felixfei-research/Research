import LiebActualHilbertSaturation

/-! Genuine supported Sobolev graph truncation and strong removal of
the smooth bounded Hilbert saturation. Values retain the form of a
scalar multiple of the original wavefunction; this matters for the
density-weighted derivative of the eventual multiplier. -/
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_saturation_graph (Ω : Set X) (F : ActualPhysicalConfigApprox N d H)
    (hF : ActualConfigDirichletSupported Ω F) (ε : ℝ) (hε : 0<ε) :
    ∃ G : ActualPhysicalConfigApprox N d H,ActualConfigDirichletSupported Ω G ∧
      G.value=(fun x=>actualSaturation ε (F.value x)) ∧
      G.jet=(fun i x=>actualSaturationJet ε (F.value x) (F.jet i x)) := by
  exact actual_smooth_bounded_map_Dirichlet_graph Ω F hF (actualSaturation ε) (actualSaturationJet ε) 2
    (actual_saturation_derivative ε hε) (actual_saturation_jet_continuous ε hε)
    (fun x=>by simpa using actual_saturation_jet_bound ε hε x) (by simp [actualSaturation])

theorem actual_saturation_jet_limit (ε : ℕ→ℝ) (hε : Tendsto ε atTop (𝓝 0)) (u:H) :
    Tendsto (fun n=>actualSaturationJet (ε n) u) atTop (𝓝 (ContinuousLinearMap.id ℝ H)) := by
  have hC : Tendsto (fun n=>actualSaturationCoeff (ε n) u) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add (hε.mul (tendsto_const_nhds (x:=‖u‖^2)))
    have h' := (Real.continuous_sqrt.tendsto _).comp h
    have h'' : Tendsto (fun n=>Real.sqrt (1+ε n*‖u‖^2)) atTop (𝓝 1) := by simpa using h'
    simpa only [actualSaturationCoeff,inv_one] using h''.inv₀ one_ne_zero
  have hD : Tendsto (fun n=>ε n*(actualSaturationCoeff (ε n) u)^3) atTop (𝓝 0) := by
    simpa using hε.mul (hC.pow 3)
  unfold actualSaturationJet
  simpa only [one_smul,zero_smul,sub_zero] using (hC.smul (tendsto_const_nhds (x:=ContinuousLinearMap.id ℝ H))).sub
    (hD.smul (tendsto_const_nhds (x:=(innerSL ℝ u).smulRight u)))

theorem actual_saturation_value_limit (ε : ℕ→ℝ) (hε : Tendsto ε atTop (𝓝 0)) (u:H) :
    Tendsto (fun n=>actualSaturationCoeff (ε n) u) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add (hε.mul (tendsto_const_nhds (x:=‖u‖^2)))
  have h' := (Real.continuous_sqrt.tendsto _).comp h
  have h'' : Tendsto (fun n=>Real.sqrt (1+ε n*‖u‖^2)) atTop (𝓝 1) := by simpa using h'
  simpa only [actualSaturationCoeff,inv_one] using h''.inv₀ one_ne_zero

theorem actual_saturation_graph_strong_removal (F : ActualPhysicalConfigApprox N d H)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖actualSaturation (ε n) (F.value x)-F.value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualSaturationJet (ε n) (F.value x) (F.jet i x)-F.jet i x‖^2) atTop (𝓝 0) := by
  let a n x := actualSaturationCoeff (ε n) (F.value x)
  have hA n : AEStronglyMeasurable (a n) volume := by
    have hM : AEStronglyMeasurable (fun x=>Real.sqrt (1+ε n*‖F.value x‖^2)) volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul (F.valueMem.aestronglyMeasurable.norm.pow 2)))
    exact hM.aemeasurable.inv.aestronglyMeasurable
  have h := actual_variable_bounded_product_L2_limit volume a (fun _=>1) (fun _=>⟨zero_le_one,le_rfl⟩)
    aestronglyMeasurable_const F.value (fun _=>F.value)
    (fun n x=>⟨(actual_saturation_coeff_bounds (ε n) (hε n) (F.value x)).1.le,(actual_saturation_coeff_bounds (ε n) (hε n) (F.value x)).2.1⟩)
    hA F.valueMem.aestronglyMeasurable (fun _=>F.valueMem.aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq_norm F.valueMem.aestronglyMeasurable).mp F.valueMem)
    (fun _=>(memLp_two_iff_integrable_sq_norm F.valueMem.aestronglyMeasurable).mp F.valueMem)
    (fun _=>by simp) (by simp) (Eventually.of_forall fun x=>Or.inr (actual_saturation_value_limit ε hεL (F.value x)))
  refine ⟨by simpa only [a,actualSaturation,one_smul] using h,?_⟩
  intro i
  have ht := actual_bounded_CLM_L2_strong volume (fun n x=>actualSaturationJet (ε n) (F.value x))
    (fun _=>ContinuousLinearMap.id ℝ H) (fun _=>F.jet i) (F.jet i) 2 (by norm_num)
    (fun n x=>actual_saturation_jet_bound (ε n) (hε n) (F.value x))
    (fun _=>ContinuousLinearMap.norm_id_le.trans (by norm_num))
    (fun n=>(actual_saturation_jet_continuous (ε n) (hε n)).comp_aestronglyMeasurable F.valueMem.aestronglyMeasurable)
    aestronglyMeasurable_const (fun _=>F.jetMem i) (F.jetMem i) (by simp)
    (Eventually.of_forall fun x=>actual_saturation_jet_limit ε hεL (F.value x))
  simpa only [ContinuousLinearMap.id_apply] using ht

#print axioms actual_saturation_graph
#print axioms actual_saturation_jet_limit
#print axioms actual_saturation_value_limit
#print axioms actual_saturation_graph_strong_removal
end LiebFiniteSpinSewing
