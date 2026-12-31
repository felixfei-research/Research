import GarrigueEnsembleLiftedColumns

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate BigOperators
open Set
namespace GarrigueFull
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ τ:Type*}

theorem lifted_ensemble_finite_probe (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (u:ι→V) (hu:Summable (fun i=>‖u i‖^2)) (v:κ→V)
    (hv:Summable (fun j=>‖J (v j)‖^2))
    (he:ensembleOperator (fun i=>J (u i))=ensembleOperator (fun j=>J (v j)))
    (s:Finset κ) (y:V) :
    (∑ j∈s,‖⟪v j,y⟫_ℂ‖^2)≤Complex.re ⟪y,ensembleOperator u y⟫_ℂ := by
  let T:Set V := {y| (∑ j∈s,‖⟪v j,y⟫_ℂ‖^2)≤Complex.re ⟪y,ensembleOperator u y⟫_ℂ}
  have hT:IsClosed T := isClosed_le
    (continuous_finset_sum _ fun j _=>(innerSL ℂ (v j)).continuous.norm.pow 2)
    (Complex.continuous_re.comp (continuous_id.inner (ensembleOperator u).continuous))
  have hR : Set.range J.adjoint ⊆ T := by
    rintro _ ⟨x,rfl⟩
    change (∑ j∈s,‖⟪v j,J.adjoint x⟫_ℂ‖^2)≤_
    simp_rw [ContinuousLinearMap.adjoint_inner_right]
    have hs := (ensembleOperator_pair_real (fun j=>J (v j)) hv x).summable.sum_le_tsum s (fun _ _=>sq_nonneg _)
    rw [(ensembleOperator_pair_real (fun j=>J (v j)) hv x).tsum_eq,←he,
      ←(ensembleOperator_pair_real (fun i=>J (u i)) (ensembleMap_summable J u hu) x).tsum_eq] at hs
    simp_rw [←ContinuousLinearMap.adjoint_inner_right] at hs
    simpa only [ContinuousLinearMap.adjoint_inner_right] using hs.trans_eq (ensembleOperator_pair_real u hu (J.adjoint x)).tsum_eq
  have hcl := (adjoint_dense_of_injective J hJ).closure_range
  have hU := closure_minimal hR hT
  rw [hcl] at hU
  exact hU (mem_univ y)

theorem lifted_ensemble_summable_energy (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (u:ι→V) (hu:Summable (fun i=>‖u i‖^2)) (v:κ→V)
    (hv:Summable (fun j=>‖J (v j)‖^2))
    (he:ensembleOperator (fun i=>J (u i))=ensembleOperator (fun j=>J (v j)))
    (b:HilbertBasis τ ℂ V) :
    Summable (fun j=>‖v j‖^2) ∧ (∑' j,‖v j‖^2)≤∑' i,‖u i‖^2 := by
  have hB (s:Finset κ) : (∑ j∈s,‖v j‖^2)≤∑' i,‖u i‖^2 := by
    have hP : ENNReal.ofReal (∑ j∈s,‖v j‖^2)≤ENNReal.ofReal (∑' i,‖u i‖^2) := by
      calc
        _ = ∑ j∈s,∑' k,ENNReal.ofReal (‖⟪v j,b k⟫_ℂ‖^2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
          exact Finset.sum_congr rfl fun j _=>by
            rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (basis_squared_coeff_sum b (v j)).summable,
              (basis_squared_coeff_sum b (v j)).tsum_eq]
        _ = ∑' k,∑ j∈s,ENNReal.ofReal (‖⟪v j,b k⟫_ℂ‖^2) := by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            rw [ih,ENNReal.tsum_add]
        _ ≤ positiveTrace b (ensembleOperator u) := by
          unfold positiveTrace
          apply ENNReal.tsum_le_tsum
          intro k
          rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (lifted_ensemble_finite_probe J hJ u hu v hv he s (b k))
        _ = _ := ensembleOperator_trace b u hu
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _=>sq_nonneg _)).mp hP
  have hs : Summable (fun j=>‖v j‖^2) := summable_of_sum_le (fun _=>sq_nonneg _) hB
  exact ⟨hs,hs.tsum_le_of_sum_le hB⟩

#print axioms lifted_ensemble_finite_probe
#print axioms lifted_ensemble_summable_energy
end GarrigueFull
