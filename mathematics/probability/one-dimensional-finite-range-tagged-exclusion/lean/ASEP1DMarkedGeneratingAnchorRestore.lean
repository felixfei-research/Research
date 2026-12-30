import ASEP1DMarkedFiniteSimulatedEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2600000
def pseudoMarkedSupport:Finset ℤ:={-2,-1,1,2}
theorem pseudoMarkedEnergy_eq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (B:ℤ) (F:(ℤ→Bool)→ℝ):
    markedFiniteEnergy ρ hρ hρ1 pseudoMarkedSupport (fun _=>1) B F=
      ∑e∈localArrowAlphabet B,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1:=by
  unfold markedFiniteEnergy localArrowAlphabet pseudoMarkedSupport
  rw [Finset.sum_product,Finset.sum_comm]
  simp
def generatingAnchorControl (S:Finset ℤ) (p:ℤ→ℝ) (R:ℤ):Prop:=
  ∃B:ℤ,∃C:ℝ,0≤B∧0≤C∧∀(ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M),
    (∫η in anchorVacancySet R,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤
      C*markedFiniteEnergy ρ hρ hρ1 S p B F
theorem generatingAnchorControl_exists (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (R:ℤ) (hR:0≤R):
    generatingAnchorControl S p R:=by
  obtain ⟨B,C,hB,hC,H⟩:=markedLocalSimulatedEnergy S p hp hS hgen hdiv L hL hZ (R+4*((2*R.natAbs+1:ℕ):ℤ)+2)
  refine ⟨B,localAnchorRateConstant R (2*R.natAbs+1)*C,hB,mul_nonneg (localAnchorRateConstant_nonneg _ _) hC,?_⟩
  intro ρ hρ hρ1 F hF M hM
  have H0:=localAnchorVacancy_energy ρ hρ hρ1 pseudoMarkedSupport (fun _=>1) (by simp) 1 (by norm_num) (by rfl) (by simp) R hR F hF M hM
  rw [one_mul,pseudoMarkedEnergy_eq] at H0
  exact H0.trans ((mul_le_mul_of_nonneg_left (H ρ hρ hρ1 F hF M hM) (localAnchorRateConstant_nonneg _ _)).trans_eq (by ring))
def generatingRestoreControl (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ):Prop:=
  ∃B:ℤ,∃C:ℝ,0≤B∧0≤C∧∀(ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M)
    (u z:ℤ) (hz:z≠0) (hZ:|z|≤L),
    restoreArrowEnergy ρ hρ hρ1 u z F≤
      ((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*C*markedFiniteEnergy ρ hρ hρ1 S p B F
theorem generatingRestoreControl_exists (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L):
    generatingRestoreControl S p L:=by
  obtain ⟨B,C,hB,hC,H⟩:=markedLocalSimulatedEnergy S p hp hS hgen hdiv L hL hZ (L+4*((2*L.natAbs+1:ℕ):ℤ)+2)
  refine ⟨B,localAnchorRateConstant L (2*L.natAbs+1)*C,hB,mul_nonneg (localAnchorRateConstant_nonneg _ _) hC,?_⟩
  intro ρ hρ hρ1 F hF M hM u z hz hzL
  have H0:=markedRestore_globalEnergy ρ hρ hρ1 pseudoMarkedSupport (fun _=>1) (by simp) 1 (by norm_num) (by rfl) (by simp) L hL F hF M hM u z hz hzL
  rw [one_mul,pseudoMarkedEnergy_eq] at H0
  have hK:0≤((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*localAnchorRateConstant L (2*L.natAbs+1):=by have h:=localAnchorRateConstant_nonneg L (2*L.natAbs+1);positivity
  have H1:=mul_le_mul_of_nonneg_left (H ρ hρ hρ1 F hF M hM) hK
  unfold restoreArrowEnergy
  exact H0.trans (by convert H1 using 1 <;> ring)
#print axioms pseudoMarkedEnergy_eq
#print axioms generatingAnchorControl_exists
#print axioms generatingRestoreControl_exists
end
end ASEP1D
