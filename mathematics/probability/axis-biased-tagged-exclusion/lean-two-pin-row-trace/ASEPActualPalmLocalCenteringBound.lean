import ASEPActualPalmLocalPermutationWord
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualLocalAverageCenteringBound (S:Finset Site) (g:GlobalCloudL2) (r:ℝ) (hr:0≤r)
    (hS:∀a∈S,∀b∈S,‖actualCloudPermutationLp (Equiv.swap a b) g-g‖≤r):
    ‖g-actualLocalPermutationAverage S g‖≤actualLocalPermutationWordBound S.card*r:=by
  let G:=Equiv.Perm {a // a∈S}
  let c:ℂ:=(Fintype.card G:ℂ)⁻¹
  have hcard:0<Fintype.card G:=Fintype.card_pos
  have hc:(Fintype.card G:ℂ)≠0:=by exact_mod_cast hcard.ne'
  have hs:g=(c • ∑_e:G,g):=by
    rw [Finset.sum_const,Finset.card_univ]
    rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    simp [c,hc]
  have hdiff:g-actualLocalPermutationAverage S g=c • (∑e:G,(g-actualLocalPermutationLp S e g)):=by
    unfold actualLocalPermutationAverage
    change g-c • (∑e:G,actualLocalPermutationLp S e g)=_
    rw [Finset.sum_sub_distrib,smul_sub]
    rw [←hs]
  rw [hdiff,norm_smul]
  have hnorm:‖c‖=(Fintype.card G:ℝ)⁻¹:=by simp [c,norm_inv]
  rw [hnorm]
  calc
    _≤(Fintype.card G:ℝ)⁻¹*∑e:G,‖g-actualLocalPermutationLp S e g‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(Fintype.card G:ℝ)⁻¹*∑_e:G,((actualLocalPermutationWordBound S.card:ℝ)*r):=by
      gcongr with e _
      rw [norm_sub_rev]
      exact actualLocalPermutationNormBound S g r hr hS e
    _=(actualLocalPermutationWordBound S.card:ℝ)*r:=by
      simp [Finset.sum_const,nsmul_eq_mul,show (Fintype.card G:ℝ)≠0 by exact_mod_cast hcard.ne',mul_assoc]

#print axioms actualLocalAverageCenteringBound
end
end ASEPTwoPin
