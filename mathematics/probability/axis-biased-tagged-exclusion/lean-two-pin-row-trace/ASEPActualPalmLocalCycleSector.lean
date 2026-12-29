import ASEPActualPalmGlobalVacancyAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualLocalCycleLpAdjoint {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (v:ι→Site) (e:ι≃ι) (u g:GlobalCloudL2):
    inner ℂ u (actualLocalCycleLp ρ hρ hρ1 v e g)= -inner ℂ (actualLocalCycleLp ρ hρ hρ1 v e u) g:=by
  unfold actualLocalCycleLp
  rw [inner_sum,sum_inner,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _=>actualPureSkewConnectorLpAdjoint ρ hρ hρ1 _ _ u g

theorem actualLocalCycleLpSectorFromSwaps {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (S:Finset Site) (v:ι→Site) (hv:∀i,v i∈S) (e:ι≃ι) (u g:GlobalCloudL2) (r s:ℝ) (hr:0≤r) (hs:0≤s)
    (hu:∀a∈S,∀b∈S,‖actualCloudPermutationLp (Equiv.swap a b) u-u‖≤r)
    (hg:∀a∈S,∀b∈S,‖actualCloudPermutationLp (Equiv.swap a b) g-g‖≤s):
    ‖inner ℂ u (actualLocalCycleLp ρ hρ hρ1 v e g)‖≤
      2*(Fintype.card ι:ℝ)*actualLocalPermutationWordBound S.card*r*s:=by
  have h0:inner ℂ (actualLocalPermutationAverage S u) (actualLocalCycleLp ρ hρ hρ1 v e g)=0:=by
    rw [actualLocalCycleLpAdjoint,actualLocalCycleLpAnnihilatesAverage ρ hρ hρ1 S v hv e u];simp
  have h1:inner ℂ u (actualLocalCycleLp ρ hρ hρ1 v e g)=
      inner ℂ (u-actualLocalPermutationAverage S u) (actualLocalCycleLp ρ hρ hρ1 v e g):=by rw [inner_sub_left,h0,sub_zero]
  rw [h1]
  have hC:‖actualLocalCycleLp ρ hρ hρ1 v e g‖≤2*(Fintype.card ι:ℝ)*s:=by
    apply (actualLocalCycleLpNorm ρ hρ hρ1 v e g).trans
    have H:∑i,‖actualCloudPermutationLp (Equiv.swap (v i) (v (e i))) g-g‖≤∑_i:ι,s:=
      Finset.sum_le_sum fun i _=>hg _ (hv i) _ (hv _)
    simpa [Finset.sum_const,nsmul_eq_mul,mul_assoc] using mul_le_mul_of_nonneg_left H (by norm_num:0≤(2:ℝ))
  calc
    _≤‖u-actualLocalPermutationAverage S u‖*‖actualLocalCycleLp ρ hρ hρ1 v e g‖:=norm_inner_le_norm _ _
    _≤((actualLocalPermutationWordBound S.card:ℝ)*r)*(2*(Fintype.card ι:ℝ)*s):=
      mul_le_mul (actualLocalAverageCenteringBound S u r hr hu) hC (norm_nonneg _) (by positivity)
    _=_:=by ring

def actualLocalCompleteSwapMass (S:Finset Site) (u:GlobalCloudL2):ℝ:=
  ∑a∈S,∑b∈S,‖actualCloudPermutationLp (Equiv.swap a b) u-u‖^2

theorem actualLocalCompleteSwapMassNonneg (S:Finset Site) (u:GlobalCloudL2):0≤actualLocalCompleteSwapMass S u:=by
  unfold actualLocalCompleteSwapMass
  positivity

theorem actualLocalCompleteSwapPointwise (S:Finset Site) (u:GlobalCloudL2) (a b:Site) (ha:a∈S) (hb:b∈S):
    ‖actualCloudPermutationLp (Equiv.swap a b) u-u‖≤Real.sqrt (actualLocalCompleteSwapMass S u):=by
  apply (Real.le_sqrt (norm_nonneg _) (actualLocalCompleteSwapMassNonneg S u)).mpr
  unfold actualLocalCompleteSwapMass
  exact (Finset.single_le_sum (fun b _=>sq_nonneg ‖actualCloudPermutationLp (Equiv.swap a b) u-u‖) hb).trans
    (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>sq_nonneg ‖actualCloudPermutationLp (Equiv.swap a b) u-u‖)) ha)

theorem actualLocalCycleLpSector {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (S:Finset Site) (v:ι→Site) (hv:∀i,v i∈S) (e:ι≃ι) (u g:GlobalCloudL2):
    ‖inner ℂ u (actualLocalCycleLp ρ hρ hρ1 v e g)‖≤
      2*(Fintype.card ι:ℝ)*actualLocalPermutationWordBound S.card*
      Real.sqrt (actualLocalCompleteSwapMass S u)*Real.sqrt (actualLocalCompleteSwapMass S g):=
  actualLocalCycleLpSectorFromSwaps ρ hρ hρ1 S v hv e u g _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun a ha b hb=>actualLocalCompleteSwapPointwise S u a b ha hb)
    (fun a ha b hb=>actualLocalCompleteSwapPointwise S g a b ha hb)

#print axioms actualLocalCycleLpAdjoint
#print axioms actualLocalCycleLpSector
end
end ASEPTwoPin
