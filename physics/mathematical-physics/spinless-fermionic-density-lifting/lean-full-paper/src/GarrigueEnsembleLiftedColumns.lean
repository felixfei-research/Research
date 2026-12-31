import GarrigueAdjointRangeBound

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace GarrigueFull
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}

theorem adjoint_dense_of_injective (J:V→L[ℂ] H) (hJ:Function.Injective J) :
    DenseRange J.adjoint := by
  rw [denseRange_iff_closure_range]
  have he : (LinearMap.range J.adjoint.toLinearMap).topologicalClosure=⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    change (LinearMap.range J.adjoint)ᗮ=⊥
    rw [ContinuousLinearMap.orthogonal_range,ContinuousLinearMap.adjoint_adjoint]
    exact LinearMap.ker_eq_bot.mpr hJ
  exact congrArg (fun p:Submodule ℂ V=>(p:Set V)) he

theorem ensemble_lift_each_column (J:V→L[ℂ] H) (u:ι→V)
    (hu:Summable (fun i=>‖u i‖^2)) (a:κ→H) (ha:Summable (fun j=>‖a j‖^2))
    (he:ensembleOperator (fun i=>J (u i))=ensembleOperator a) :
    ∀ j,∃ v:V,J v=a j ∧ ‖v‖≤Real.sqrt (∑' i,‖u i‖^2) := by
  let M := ∑' i,‖u i‖^2
  have hM:0≤M:=tsum_nonneg fun _=>sq_nonneg _
  intro j
  apply adjoint_range_of_dual_bound J (a j) (Real.sqrt M) (Real.sqrt_nonneg _) 
  intro x
  have hD : (∑' k,‖⟪a k,x⟫_ℂ‖^2) = ∑' i,‖⟪u i,J.adjoint x⟫_ℂ‖^2 := by
    rw [(ensembleOperator_pair_real a ha x).tsum_eq,←he,
      ←(ensembleOperator_pair_real (fun i=>J (u i)) (ensembleMap_summable J u hu) x).tsum_eq]
    simp_rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : ‖⟪a j,x⟫_ℂ‖^2≤∑' k,‖⟪a k,x⟫_ℂ‖^2 :=
    (ensembleOperator_pair_real a ha x).summable.le_tsum j (fun _ _=>sq_nonneg _)
  have h2 : (∑' i,‖⟪u i,J.adjoint x⟫_ℂ‖^2)≤M*‖J.adjoint x‖^2 := by
    rw [←hu.tsum_mul_right]
    exact (ensembleOperator_pair_real u hu (J.adjoint x)).summable.tsum_le_tsum (fun i=>by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) (u i) (J.adjoint x)) 2
      simpa only [mul_pow] using h) (hu.mul_right _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hM]
  exact h1.trans (hD ▸ h2)

#print axioms adjoint_dense_of_injective
#print axioms ensemble_lift_each_column
end GarrigueFull
