import GarrigueHilbertColumnMap
import GarrigueCanonicalMatrixTail

noncomputable section
open scoped InnerProductSpace ENNReal Topology
open Filter Set
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι:Type*} [DecidableEq ι]

def canonicalColumns (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H) (h:Summable (fun i=>‖A (b i)‖^2)) :
    lp (fun _:ι=>H) 2 := hilbertColumns (fun i=>A (b i)) h

theorem canonicalColumns_dist_matrix (b:HilbertBasis ι ℂ H)
    (A B:H→L[ℂ] H) (ha:Summable (fun i=>‖A (b i)‖^2)) (hb:Summable (fun i=>‖B (b i)‖^2)) :
    dist (canonicalColumns b A ha) (canonicalColumns b B hb)=
      dist (factorMatrixLp b A ha) (factorMatrixLp b B hb) := by
  rw [dist_eq_norm,dist_eq_norm]
  have hab : Summable (fun i=>‖(A-B) (b i)‖^2) := by
    have h := hilbertColumn_summable (canonicalColumns b A ha-canonicalColumns b B hb)
    simpa only [ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply] using h
  have hM : factorMatrixLp b A ha-factorMatrixLp b B hb=factorMatrixLp b (A-B) hab := by
    apply lp.ext
    funext ij
    change factorMatrix b A ij-factorMatrix b B ij=factorMatrix b (A-B) ij
    simp [factorMatrix,ContinuousLinearMap.sub_apply,inner_sub_right]
  have hC : canonicalColumns b A ha-canonicalColumns b B hb=canonicalColumns b (A-B) hab := by
    apply lp.ext
    funext i
    rfl
  rw [hM,hC]
  have hn : ‖canonicalColumns b (A-B) hab‖^2=‖factorMatrixLp b (A-B) hab‖^2 :=
    (hilbertColumn_norm_sq (canonicalColumns b (A-B) hab)).trans (factorMatrixLp_norm b (A-B) hab).symm
  exact le_antisymm (le_of_sq_le_sq hn.le (norm_nonneg _))
    (le_of_sq_le_sq hn.ge (norm_nonneg _))

theorem canonicalColumns_compact_subsequence (b:HilbertBasis ι ℂ H)
    (A:ℕ→H→L[ℂ] H) (hA:∀ n,(A n).adjoint=A n)
    (hs:∀ n,Summable (fun i=>‖A n (b i)‖^2))
    (hm:∀ n,(∑' i,‖A n (b i)‖^2)=1)
    (htail:∀ ε:ℝ,0<ε→∃ s:Finset ι,∀ n,(∑' i,if i∈s then 0 else ‖A n (b i)‖^2)≤ε) :
    ∃ v:lp (fun _:ι=>H) 2,∃ φ:ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun n=>canonicalColumns b (A (φ n)) (hs (φ n))) atTop (𝓝 v) := by
  obtain ⟨m,φ,hφ,hmT⟩ := canonicalFactor_compact_subsequence b A hA hs hm htail
  let u n := canonicalColumns b (A (φ n)) (hs (φ n))
  have hCa : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hmT.cauchySeq) ε hε
    exact ⟨N,fun i hi j hj=>by
      change dist (canonicalColumns b (A (φ i)) (hs (φ i))) (canonicalColumns b (A (φ j)) (hs (φ j)))<ε
      rw [canonicalColumns_dist_matrix]
      exact hN i hi j hj⟩
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete hCa
  exact ⟨v,φ,hφ,hv⟩

#print axioms canonicalColumns_dist_matrix
#print axioms canonicalColumns_compact_subsequence
end GarrigueFull
