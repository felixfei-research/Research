import GarrigueEnsembleLiftedEnergy

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate
open Set
namespace GarrigueFull
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ τ:Type*}

theorem ensembleOperator_push_apply (J:V→L[ℂ] H) (u:ι→V)
    (hu:Summable (fun i=>‖u i‖^2)) (x:H) :
    ensembleOperator (fun i=>J (u i)) x=J (ensembleOperator u (J.adjoint x)) := by
  have h1 := ensembleOperator_apply_sum (fun i=>J (u i)) (ensembleMap_summable J u hu) x
  have h2 := (ensembleOperator_apply_sum u hu (J.adjoint x)).mapL J
  apply h1.unique
  simpa only [map_smul,ContinuousLinearMap.adjoint_inner_right] using h2

theorem ensembleOperator_lifted_equal (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (u:ι→V) (hu:Summable (fun i=>‖u i‖^2)) (v:κ→V)
    (hv:Summable (fun j=>‖v j‖^2))
    (he:ensembleOperator (fun i=>J (u i))=ensembleOperator (fun j=>J (v j))) :
    ensembleOperator u=ensembleOperator v := by
  have hR (x:H) : ensembleOperator u (J.adjoint x)=ensembleOperator v (J.adjoint x) := by
    apply hJ
    rw [←ensembleOperator_push_apply J u hu,←ensembleOperator_push_apply J v hv,he]
  have hC:IsClosed {x:V|ensembleOperator u x=ensembleOperator v x} :=
    isClosed_eq (ensembleOperator u).continuous (ensembleOperator v).continuous
  have hS:Set.range J.adjoint ⊆ {x:V|ensembleOperator u x=ensembleOperator v x} := by
    rintro y ⟨x,rfl⟩
    exact hR x
  have hU:=closure_minimal hS hC
  rw [(adjoint_dense_of_injective J hJ).closure_range] at hU
  ext x
  exact hU (mem_univ x)

theorem ensemble_lift_to_same_covariance (J:V→L[ℂ] H) (hJ:Function.Injective J)
    (u:ι→V) (hu:Summable (fun i=>‖u i‖^2)) (a:κ→H)
    (ha:Summable (fun j=>‖a j‖^2))
    (he:ensembleOperator (fun i=>J (u i))=ensembleOperator a)
    (b:HilbertBasis τ ℂ V) :
    ∃ v:κ→V, (∀ j,J (v j)=a j) ∧ Summable (fun j=>‖v j‖^2) ∧
      ensembleOperator v=ensembleOperator u := by
  choose v hv _ using ensemble_lift_each_column J u hu a ha he
  have hvs : Summable (fun j=>‖J (v j)‖^2) := by simpa only [hv] using ha
  have hEq : ensembleOperator (fun i=>J (u i))=ensembleOperator (fun j=>J (v j)) := by
    simpa only [hv] using he
  have hs := (lifted_ensemble_summable_energy J hJ u hu v hvs hEq b).1
  exact ⟨v,hv,hs,(ensembleOperator_lifted_equal J hJ u hu v hs hEq).symm⟩

#print axioms ensembleOperator_push_apply
#print axioms ensembleOperator_lifted_equal
#print axioms ensemble_lift_to_same_covariance
end GarrigueFull
