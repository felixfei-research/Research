import LondonActualSpinfulIMSIntegrated
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {S I T:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I][Fintype T][DecidableEq T]

/-- Equality with the previously verified physical same-cardinality
Hamiltonian, including exactly the same nuclear constant. -/
lemma london_literal_physical_coulomb_eq (y q:S→E):
    londonLiteralCoulombPotential y q=londonPhysicalCoulombPotential y q:=by
  unfold londonLiteralCoulombPotential londonPhysicalCoulombPotential londonCoulombKernel
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j:S=>‖y i-q j‖⁻¹)]
  have hNE:(∑j:S,∑i:S,‖y i-q j‖⁻¹)=∑j:S,∑i:S,‖q j-y i‖⁻¹:=by
    apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;rw [norm_sub_rev]
  rw [hNE]
  have H(a:S→E):(∑i:S,∑k:S,‖a i-a k‖⁻¹)=∑i:S,∑k∈Finset.univ.erase i,‖a i-a k‖⁻¹:=by
    apply Finset.sum_congr rfl;intro i _
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)];simp
  rw [H y,H q]
  ring

/-- Full neutral/defect signed Coulomb decomposition. The neutral
point-source term is literally the same as in R59. All ordered pair
factors are derived, no double counting or discarded unmatched charges. -/
theorem actual_london_literal_neutral_defect_decomposition (y x:S→E)(Y:I→E)(z:T→E):
    londonLiteralCoulombPotential (Sum.elim y Y) (Sum.elim (fun i=>y i+x i) z)=
      -(∑i:S,‖x i‖⁻¹)+londonFullNeutralPotential y x+londonLiteralCoulombPotential Y z+
      ∑i:S,∑j:I⊕T,londonDefectWeight j*(londonCoulombKernel (y i) (londonDefectLocation Y z j)-
        londonCoulombKernel (y i+x i) (londonDefectLocation Y z j)):=by
  have hNeutral:londonLiteralCoulombPotential y (fun i=>y i+x i) = -(∑i:S,‖x i‖⁻¹)+londonFullNeutralPotential y x:=by
    rw [london_literal_physical_coulomb_eq]
    have H:=actual_london_coulomb_neutral_decomposition y x
    have hEq:(fun i=>y i+x i)=x+y:=by funext i;simp [add_comm]
    rw [hEq];exact H
  rw [←hNeutral]
  unfold londonLiteralCoulombPotential
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Sum.elim_inl,Sum.elim_inr,londonDefectWeight,londonDefectLocation,one_mul,neg_one_mul]
  have hNN:(∑i:I,∑j:S,londonCoulombKernel (Y i) (y j))=∑j:S,∑i:I,londonCoulombKernel (y j) (Y i):=by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;rw [london_literal_coulomb_swap]
  have hEE:(∑i:T,∑j:S,londonCoulombKernel (z i) (y j+x j))=∑j:S,∑i:T,londonCoulombKernel (y j+x j) (z i):=by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;rw [london_literal_coulomb_swap]
  have hNE:(∑i:I,∑j:S,londonCoulombKernel (Y i) (y j+x j))=∑j:S,∑i:I,londonCoulombKernel (y j+x j) (Y i):=by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;rw [london_literal_coulomb_swap]
  simp_rw [hNN,hEE,hNE]
  -- Recombine the finite linear sums before scalar algebra.
  simp only [neg_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum]
  ring

#print axioms actual_london_literal_neutral_defect_decomposition
end
end LondonLower
