import LondonActualGroupedIonicReadouts
import LondonActualLiteralNeutralDefectDecomposition
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T A P:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype A][DecidableEq A][Fintype P][DecidableEq P]

lemma london_weight_integrable_const (Ψ:(A→E)→(A→Fin 2)→ℂ)(hΨ:∀σ,Continuous (fun q=>Ψ q σ))
    (hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))(c:ℝ):londonSpinWeightIntegrable μ Ψ (fun _=>c):=
  london_spin_weighted_continuous_integrable μ Ψ _ hΨ hΨS continuous_const

/-- Arbitrary true charge labels are either a fixed nucleus or one
actual translated electron coordinate. All pair kernels, including
totalized diagonal, are integrable on the actual compact wave. -/
theorem actual_london_weighted_charge_entry (hDim:Module.finrank ℝ E=3)(Y:P→E)(a:A→E)
    (Ψ:(A→E)→(A→Fin 2)→ℂ)(hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (i j:P⊕A):
    londonSpinWeightIntegrable μ Ψ (fun q=>londonCoulombKernel (Sum.elim Y (fun k=>a k+q k) i) (Sum.elim Y (fun k=>a k+q k) j)):=by
  cases i with
  | inl i=>
    cases j with
    | inl j=>exact london_weight_integrable_const μ Ψ hΨ hΨS (londonCoulombKernel (Y i) (Y j))
    | inr j=>exact london_spin_weighted_nuclear_integrable μ hDim Ψ hΨ hΨS j (a j) (Y i)
  | inr i=>
    cases j with
    | inl j=>
      change londonSpinWeightIntegrable μ Ψ (fun q=>londonCoulombKernel (a i+q i) (Y j))
      rw [show (fun q:A→E=>londonCoulombKernel (a i+q i) (Y j))=(fun q=>londonCoulombKernel (Y j) (a i+q i)) from funext (fun q=>london_literal_coulomb_swap _ _)]
      exact london_spin_weighted_nuclear_integrable μ hDim Ψ hΨ hΨS i (a i) (Y j)
    | inr j=>
      by_cases h:i=j
      · subst j;intro σ;simp [londonCoulombKernel]
      · exact london_spin_weighted_pair_integrable μ hDim Ψ hΨ hΨS i j (a i) (a j) h

lemma london_neutral_pair_point_readout (y x:S→E)(i j:S):
    londonNeutralPairPotential (y j-y i) (x i) (x j)=
      londonCoulombKernel (y i) (y j)+londonCoulombKernel (y i+x i) (y j+x j)-
        londonCoulombKernel (y i) (y j+x j)-londonCoulombKernel (y j) (y i+x i):=by
  unfold londonNeutralPairPotential londonCoulombKernel
  rw [norm_sub_rev (y j) (y i),show y j-y i+x j-x i= -((y i+x i)-(y j+x j)) by abel,norm_neg,
    show y j-y i+x j= -((y i)-(y j+x j)) by abel,norm_neg,
    show y j-y i-x i=y j-(y i+x i) by abel]

/-- All actual neutral pair potential terms are integrable. The
literal finite neutral sum agrees with the R54/R59 pair integral. -/
theorem actual_london_weighted_neutral_pair (hDim:Module.finrank ℝ E=3)(y:S→E)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (i j:S)(hij:i≠j):
    londonSpinWeightIntegrable μ Ψ (fun q=>londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))):=by
  let a:((S⊕T)→E):=Sum.elim y (fun _=>0)
  have H1:=london_weight_integrable_const μ Ψ hΨ hΨS (londonCoulombKernel (y i) (y j))
  have H2:=london_spin_weighted_pair_integrable μ hDim Ψ hΨ hΨS (Sum.inl i) (Sum.inl j) (y i) (y j) (fun h=>hij (Sum.inl.inj h))
  have H3:=london_spin_weighted_nuclear_integrable μ hDim Ψ hΨ hΨS (Sum.inl j) (y j) (y i)
  have H4:=london_spin_weighted_nuclear_integrable μ hDim Ψ hΨ hΨS (Sum.inl i) (y i) (y j)
  rw [show (fun q:(S⊕T)→E=>londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j)))=(fun q=>londonCoulombKernel (y i) (y j)+londonCoulombKernel (y i+q (Sum.inl i)) (y j+q (Sum.inl j))-londonCoulombKernel (y i) (y j+q (Sum.inl j))-londonCoulombKernel (y j) (y i+q (Sum.inl i))) from funext (fun q=>london_neutral_pair_point_readout y (fun i=>q (Sum.inl i)) i j)]
  exact london_spin_weighted_sub_integrable μ Ψ _ _ (london_spin_weighted_sub_integrable μ Ψ _ _ (london_spin_weighted_add_integrable μ Ψ _ _ H1 H2) H3) H4

def londonNeutralCrossDensity (y:S→E)(q:(S⊕T)→E):ℝ:=londonFullNeutralPotential y (fun i=>q (Sum.inl i))

theorem actual_london_neutral_cross_weighted_readout (hDim:Module.finrank ℝ E=3)(y:S→E)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ)):
    londonSpinWeightIntegrable μ Ψ (londonNeutralCrossDensity y)∧
    londonSpinfulAssignedNeutralCoulomb μ y Ψ=londonSpinWeighted μ Ψ (londonNeutralCrossDensity y):=by
  have hP(i j:S):londonSpinWeightIntegrable μ Ψ (fun q=>if i=j then 0 else londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))):=by
    by_cases h:i=j
    · simp only [h,if_true];exact london_weight_integrable_const μ Ψ hΨ hΨS 0
    · simp only [h,if_false];exact actual_london_weighted_neutral_pair μ hDim y Ψ hΨ hΨS i j h
  have hEq:(londonNeutralCrossDensity (T:=T) y)=(fun q=>(1/2:ℝ)*∑i:S,∑j:S,if i=j then 0 else londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))):=by
    funext q;unfold londonNeutralCrossDensity londonFullNeutralPotential
    rw [london_offdiag_sum_full]
  rw [hEq]
  refine ⟨london_spin_weighted_const_mul_integrable μ Ψ _ _ (london_spin_weighted_sum_integrable μ Finset.univ Ψ _ (fun i _=>london_spin_weighted_sum_integrable μ Finset.univ Ψ _ (fun j _=>hP i j))),?_⟩
  unfold londonSpinfulAssignedNeutralCoulomb londonComplexAssignedNeutralCoulomb londonSpinWeighted
  apply Finset.sum_congr rfl;intro σ _
  simp_rw [mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>hP i j σ))]
  simp_rw [integral_finset_sum Finset.univ (fun j _=>hP _ j σ)]
  congr 1
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  by_cases h:i=j <;> simp [h]

#print axioms actual_london_weighted_charge_entry
#print axioms actual_london_neutral_cross_weighted_readout
end
end LondonLower
