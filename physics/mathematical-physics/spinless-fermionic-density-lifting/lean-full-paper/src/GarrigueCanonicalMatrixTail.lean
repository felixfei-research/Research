import GarrigueHilbertMatrixCompactness

noncomputable section
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators
open Filter Set
namespace GarrigueFull
variable {ι:Type*} [DecidableEq ι]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem canonicalFactor_matrix_tail (b:HilbertBasis ι ℂ H) (A:H→L[ℂ] H)
    (hA:A.adjoint=A) (hs:Summable (fun i=>‖A (b i)‖^2)) (s:Finset ι) :
    (∑' ij:ι×ι,if ij∈s.product s then 0 else ‖factorMatrix b A ij‖^2) ≤
      2*(∑' i,if i∈s then 0 else ‖A (b i)‖^2) := by
  let f : ι×ι→ℝ := fun ij=>‖factorMatrix b A ij‖^2
  let g : ι×ι→ℝ := fun ij=>if ij.1∈s then 0 else f ij
  let k : ι×ι→ℝ := fun ij=>if ij.2∈s then 0 else f ij
  have hf := factorMatrix_summable b A hs
  have hg : Summable g := Summable.of_nonneg_of_le (by intro ij; dsimp [g]; split <;> positivity)
    (by intro ij; dsimp [g,f]; split <;> first | exact le_refl _ | positivity) hf
  have hk : Summable k := Summable.of_nonneg_of_le (by intro ij; dsimp [k]; split <;> positivity)
    (by intro ij; dsimp [k,f]; split <;> first | exact le_refl _ | positivity) hf
  have hgSum : (∑' ij,g ij) = ∑' i,if i∈s then 0 else ‖A (b i)‖^2 := by
    rw [hg.tsum_prod]
    congr 1; funext i
    by_cases hi:i∈s
    · simp [g,hi]
    · simpa [g,hi,f] using (factorMatrix_row_norm b A i).tsum_eq
  have hkSum : (∑' ij,k ij) = ∑' ij,g ij := by
    rw [← (Equiv.prodComm ι ι).tsum_eq k]
    congr 1; funext ij
    rcases ij with ⟨i,j⟩
    dsimp [k,g,f]
    by_cases h:i∈s
    · simp [h]
    · simp [h,selfAdjoint_factorMatrix_transpose b A hA j i]
  let F : ι×ι→ℝ := fun ij=>if ij∈s.product s then 0 else f ij
  have hF : Summable F := Summable.of_nonneg_of_le (by intro ij; dsimp [F]; split <;> positivity)
    (by intro ij; dsimp [F,f]; split <;> first | exact le_refl _ | positivity) hf
  have hp ij : F ij ≤ g ij+k ij := by
    rcases ij with ⟨i,j⟩
    dsimp [F,g,k]
    simp only [Finset.mem_product]
    by_cases hi:i∈s <;> by_cases hj:j∈s <;> simp [hi,hj,f] <;> positivity
  change (∑' ij,F ij) ≤ _
  calc
    _ ≤ (∑' ij : ι×ι, (g ij+k ij)) := hF.tsum_le_tsum hp (hg.add hk)
    _ = _ := by rw [hg.tsum_add hk,hkSum,hgSum]; ring

theorem canonicalFactor_compact_subsequence (b:HilbertBasis ι ℂ H)
    (A:ℕ→H→L[ℂ] H) (hA:∀ n,(A n).adjoint=A n)
    (hs:∀ n,Summable (fun i=>‖A n (b i)‖^2))
    (hm:∀ n,(∑' i,‖A n (b i)‖^2)=1)
    (htail:∀ ε:ℝ,0<ε→∃ s:Finset ι,∀ n,(∑' i,if i∈s then 0 else ‖A n (b i)‖^2)≤ε) :
    ∃ v:lp (fun _:ι×ι=>ℂ) 2,∃ φ:ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun n=>factorMatrixLp b (A (φ n)) (hs (φ n))) atTop (nhds v) := by
  let z n := factorMatrixLp b (A n) (hs n)
  have hZ n : ‖z n‖≤1 := by
    have hn := factorMatrixLp_norm b (A n) (hs n)
    rw [hm] at hn
    exact le_of_sq_le_sq (by simpa [z] using hn.le) (by norm_num:0≤(1:ℝ))
  apply matrixLp_tight_subsequence z 1 hZ
  intro ε hε
  obtain ⟨s,hs'⟩ := htail (ε^2/2) (by positivity)
  refine ⟨s.product s,fun n=>?_⟩
  exact (canonicalFactor_matrix_tail b (A n) (hA n) (hs n) s).trans (by linarith [hs' n])

#print axioms canonicalFactor_matrix_tail
#print axioms canonicalFactor_compact_subsequence
end GarrigueFull
