import GarrigueCanonicalMatrixTail

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace GarrigueFull
variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι κ τ:Type*}

theorem ensembleMap_summable (L:H→L[ℂ] K) (a:ι→H)
    (ha:Summable (fun i=>‖a i‖^2)) : Summable (fun i=>‖L (a i)‖^2) :=
  Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun i=>by
    have h:=pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (a i)) 2
    simpa only [mul_pow] using h) (ha.mul_left (‖L‖^2))

theorem ensembleOperator_diag_probe (a:ι→H) (ha:Summable (fun i=>‖a i‖^2))
    (L:H→L[ℂ] K) (v:K) :
    (∑' i,‖⟪L (a i),v⟫_ℂ‖^2)=Complex.re ⟪L.adjoint v,ensembleOperator a (L.adjoint v)⟫_ℂ := by
  calc
    _ = ∑' i,‖⟪a i,L.adjoint v⟫_ℂ‖^2 := by
      congr 1;funext i;rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := (ensembleOperator_pair_real a ha (L.adjoint v)).tsum_eq

theorem ensembleOperator_boundedProbe_equal (a:ι→H) (c:κ→H)
    (ha:Summable (fun i=>‖a i‖^2)) (hc:Summable (fun i=>‖c i‖^2))
    (h:ensembleOperator a=ensembleOperator c) (L:H→L[ℂ] K)
    (b:HilbertBasis τ ℂ K) :
    (∑' i,‖L (a i)‖^2)=(∑' j,‖L (c j)‖^2) := by
  have hA:=ensembleOperator_trace b (fun i=>L (a i)) (ensembleMap_summable L a ha)
  have hC:=ensembleOperator_trace b (fun i=>L (c i)) (ensembleMap_summable L c hc)
  have hT:positiveTrace b (ensembleOperator (fun i=>L (a i)))=
      positiveTrace b (ensembleOperator (fun i=>L (c i))) := by
    unfold positiveTrace
    congr 1;funext j
    rw [←(ensembleOperator_pair_real (fun i=>L (a i)) (ensembleMap_summable L a ha) (b j)).tsum_eq,
      ←(ensembleOperator_pair_real (fun i=>L (c i)) (ensembleMap_summable L c hc) (b j)).tsum_eq]
    simp only [ensembleOperator_diag_probe a ha L,ensembleOperator_diag_probe c hc L,h]
  rw [hA,hC] at hT
  have he:=congrArg ENNReal.toReal hT
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _))] using he

#print axioms ensembleMap_summable
#print axioms ensembleOperator_diag_probe
#print axioms ensembleOperator_boundedProbe_equal
end GarrigueFull
