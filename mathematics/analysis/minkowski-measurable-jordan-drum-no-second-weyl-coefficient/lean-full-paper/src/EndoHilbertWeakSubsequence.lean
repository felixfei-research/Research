import EndoLpWeakSubsequence
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
open Real Set Filter MeasureTheory TopologicalSpace Function
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem endo_orthonormal_countable [SeparableSpace H] {J : Type*} (v : J→H) (hv : Orthonormal ℝ v) :
    Countable J := by
  let S : J→Set H := fun j=>Metric.ball (v j) (1/3)
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro x hi hj
    have E : ‖v i-v j‖^2=2 := by
      rw [norm_sub_sq_real, hv.1 i,hv.1 j,hv.2 hij]
      norm_num
    have hi' : dist (v i) x<1/3 := by simpa [S,Metric.mem_ball,dist_comm] using hi
    have hj' : dist x (v j)<1/3 := hj
    have hd' : ‖v i-v j‖<2/3 := by
      rw [←dist_eq_norm]
      linarith [dist_triangle (v i) x (v j)]
    nlinarith [norm_nonneg (v i-v j)]
  exact hd.countable_of_isOpen_disjoint (fun _=>Metric.isOpen_ball)
    (fun j=>⟨v j,Metric.mem_ball_self (by norm_num)⟩)

theorem endo_hilbert_weak_subseq_separable [SeparableSpace H] (u : ℕ→H) (M : ℝ)
    (hu : ∀ n,‖u n‖≤M) :
    ∃ v : H,∃ φ : ℕ→ℕ,StrictMono φ ∧ ‖v‖≤M ∧
      ∀ L : H→L[ℝ]ℝ,Tendsto (fun n=>L (u (φ n))) atTop (𝓝 (L v)) := by
  obtain ⟨J,B,_⟩ := exists_hilbertBasis (𝕜:=ℝ) (E:=H)
  letI : Countable J := endo_orthonormal_countable B B.orthonormal
  classical
  obtain ⟨z,φ,hφ,hz,hW⟩ := endo_lp_weak_subseq (fun n=>B.repr (u n)) M
    (fun n=>by simpa using hu n)
  let v := B.repr.symm z
  refine ⟨v,φ,hφ,by simpa [v] using hz,fun L=>?_⟩
  let w := (InnerProductSpace.toDual ℝ H).symm L
  have hL (x : H) : L x = ⟪w,x⟫_ℝ := (InnerProductSpace.toDual_symm_apply (x:=x) (y:=L)).symm
  simp_rw [hL]
  have HV : Tendsto (fun n=>⟪B.repr w,B.repr (u (φ n))⟫_ℝ) atTop (𝓝 ⟪B.repr w,z⟫_ℝ) := hW _
  simpa [v,←B.repr.inner_map_map w (B.repr.symm z)] using HV

theorem endo_hilbert_weak_subseq (u : ℕ→H) (M : ℝ) (hu : ∀ n,‖u n‖≤M) :
    ∃ v : H,∃ φ : ℕ→ℕ,StrictMono φ ∧ ‖v‖≤M ∧
      ∀ L : H→L[ℝ]ℝ,Tendsto (fun n=>L (u (φ n))) atTop (𝓝 (L v)) := by
  let K := (Submodule.span ℝ (range u)).topologicalClosure
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsep : TopologicalSpace.IsSeparable (K : Set H) :=
    ((countable_range u).isSeparable.span (R:=ℝ)).closure
  letI : SeparableSpace K := hsep.separableSpace
  let v (n : ℕ) : K := ⟨u n,Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  obtain ⟨w,φ,hφ,hw,H⟩ := endo_hilbert_weak_subseq_separable v M (fun n=>hu n)
  refine ⟨w.val,φ,hφ,hw,fun L=>?_⟩
  exact H (L.comp K.subtypeL)
#print axioms endo_hilbert_weak_subseq
end EndoConnected
