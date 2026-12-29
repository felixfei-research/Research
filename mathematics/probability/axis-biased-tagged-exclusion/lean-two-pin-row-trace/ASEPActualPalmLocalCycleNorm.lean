import ASEPActualPalmLocalPermutationAverage
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPureSkewConnectorLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (g:GlobalCloudL2):GlobalCloudL2:=
  actualVacancyPackedLp ρ hρ hρ1 b (actualCloudPermutationLp (Equiv.swap a b) g)-
  actualVacancyPackedLp ρ hρ hρ1 a (actualCloudPermutationLp (Equiv.swap a b) g)

theorem actualPureSkewConnectorLpCoe (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (g:GlobalCloudL2) (B:Finset Site):
    actualPureSkewConnectorLp ρ hρ hρ1 a b g B=actualPureSkewConnector ρ a b g B:=by
  unfold actualPureSkewConnectorLp
  rw [lp.coeFn_sub]
  rfl

def actualLocalCycleLp {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (v:ι→Site) (e:ι≃ι) (g:GlobalCloudL2):GlobalCloudL2:=
  ∑i,actualPureSkewConnectorLp ρ hρ hρ1 (v i) (v (e i)) g

theorem actualLocalCycleLpDiff {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (v:ι→Site) (e:ι≃ι) (g:GlobalCloudL2):
    actualLocalCycleLp ρ hρ hρ1 v e g=
      ∑i,(actualVacancyPackedLp ρ hρ hρ1 (v (e i))
        (actualCloudPermutationLp (Equiv.swap (v i) (v (e i))) g-g)-
        actualVacancyPackedLp ρ hρ hρ1 (v i)
        (actualCloudPermutationLp (Equiv.swap (v i) (v (e i))) g-g)):=by
  unfold actualLocalCycleLp actualPureSkewConnectorLp
  simp_rw [actualVacancyPackedLpSub]
  simp only [sub_sub_sub_comm,Finset.sum_sub_distrib]
  have h:=Equiv.sum_comp e (fun i=>actualVacancyPackedLp ρ hρ hρ1 (v i) g)
  rw [h]
  abel

theorem actualLocalCycleLpNorm {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (v:ι→Site) (e:ι≃ι) (g:GlobalCloudL2):
    ‖actualLocalCycleLp ρ hρ hρ1 v e g‖≤2*∑i,‖actualCloudPermutationLp (Equiv.swap (v i) (v (e i))) g-g‖:=by
  rw [actualLocalCycleLpDiff]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add (actualVacancyPackedLpNorm ρ hρ hρ1 _ _) (actualVacancyPackedLpNorm ρ hρ hρ1 _ _)

theorem actualLocalCycleLpAnnihilatesAverage {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (S:Finset Site) (v:ι→Site) (hv:∀i,v i∈S) (e:ι≃ι) (g:GlobalCloudL2):
    actualLocalCycleLp ρ hρ hρ1 v e (actualLocalPermutationAverage S g)=0:=by
  apply norm_eq_zero.mp
  have h:=actualLocalCycleLpNorm ρ hρ hρ1 v e (actualLocalPermutationAverage S g)
  simp_rw [actualLocalAverageSwapInvariant S _ _ (hv _) (hv _),sub_self,norm_zero,Finset.sum_const_zero,mul_zero] at h
  exact le_antisymm h (norm_nonneg _)

#print axioms actualLocalCycleLpDiff
#print axioms actualLocalCycleLpNorm
#print axioms actualLocalCycleLpAnnihilatesAverage
end
end ASEPTwoPin
