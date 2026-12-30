import ASEP1DMarkedSignedRateBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem markedArrow_actualSimulationEnergy (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (u z:ℤ) (hz:z≠0):
    ∃B:ℤ,∃C:ℝ,0≤B∧0≤C∧∀(ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M),
    (∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1)≤
      C*markedFiniteEnergy ρ hρ hρ1 S p B F:=by
  obtain ⟨δ,hδ,hP⟩:=positiveRateFloor S p
  obtain ⟨B,C,hB,hC,H⟩:=markedArrow_signedSimulationEnergy S p hgen hdiv u z hz
  refine ⟨B+L,C*((signedArrowAlphabet S p B).card:ℝ)/δ,by omega,by positivity,?_⟩
  intro ρ hρ hρ1 F hF M hM
  have H0:=H ρ hρ hρ1 F hF M hM
  have H1:=markedSignedAlphabet_rateBound S p hp hS δ hδ hP L hL hZ ρ hρ hρ1 B hB F hF M hM
  apply H0.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  nlinarith only [mul_le_mul_of_nonneg_left H1 hC]
theorem markedFiniteSimulatedEnergy (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (E:Finset (ℤ×ℤ)) (hE:∀e∈E,e.2≠0):
    ∃B:ℤ,∃C:ℝ,0≤B∧0≤C∧∀(ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M),
    (∑e∈E,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1)≤
      C*markedFiniteEnergy ρ hρ hρ1 S p B F:=by
  induction E using Finset.induction_on with
  | empty=>exact ⟨0,0,le_rfl,le_rfl,by simp⟩
  | @insert e E he ih=>
    obtain ⟨B,C,hB,hC,H⟩:=ih (fun a ha=>hE a (Finset.mem_insert_of_mem ha))
    obtain ⟨R,D,hR,hD,J⟩:=markedArrow_actualSimulationEnergy S p hp hS hgen hdiv L hL hZ e.1 e.2 (hE e (Finset.mem_insert_self _ _))
    refine ⟨max R B,C+D,by omega,by positivity,?_⟩
    intro ρ hρ hρ1 F hF M hM
    rw [Finset.sum_insert he]
    have H0:=(H ρ hρ hρ1 F hF M hM).trans (mul_le_mul_of_nonneg_left (markedFiniteEnergy_mono ρ hρ hρ1 S p hp B (max R B) (le_max_right _ _) F) hC)
    have H1:=(J ρ hρ hρ1 F hF M hM).trans (mul_le_mul_of_nonneg_left (markedFiniteEnergy_mono ρ hρ hρ1 S p hp R (max R B) (le_max_left _ _) F) hD)
    linarith [add_le_add H1 H0]
theorem markedLocalSimulatedEnergy (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (W:ℤ):
    ∃B:ℤ,∃C:ℝ,0≤B∧0≤C∧∀(ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M),
    (∑e∈localArrowAlphabet W,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1)≤
      C*markedFiniteEnergy ρ hρ hρ1 S p B F:=
  markedFiniteSimulatedEnergy S p hp hS hgen hdiv L hL hZ _ (fun e he=>by have H:=(localArrowAlphabet_mem W e.1 e.2).mp he;intro h;rw [h,abs_zero] at H;omega)
#print axioms markedArrow_actualSimulationEnergy
#print axioms markedFiniteSimulatedEnergy
#print axioms markedLocalSimulatedEnergy
end
end ASEP1D
