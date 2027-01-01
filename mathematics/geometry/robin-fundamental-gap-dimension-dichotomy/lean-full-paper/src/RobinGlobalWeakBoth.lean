import RobinGlobalWeakAxial
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 1200000
theorem joint_global_partial_weak (D:ℕ→Region 2) {N:ℕ} (u:∀ n,Fin N→H1 (D n))
    (j:Fin 2) (M:ℝ) (hM:∀ n i,‖u n i‖≤M) :
    ∃ (φ:ℕ→ℕ) (P:Fin N→Lp ℝ 2 (volume:Measure (Point 2))),StrictMono φ ∧
      (∀ i,‖P i‖≤M) ∧ ∀ i (L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ),
        Tendsto (fun n=>L (globalPartial (D (φ n)) (u (φ n) i) j)) atTop (𝓝 (L (P i))) := by
  let F (i:Fin N) (φ:ℕ→ℕ):Prop:=∃ P:Lp ℝ 2 (volume:Measure (Point 2)),‖P‖≤M ∧
    ∀ L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ,Tendsto (fun n=>L (globalPartial (D (φ n)) (u (φ n) i) j)) atTop (𝓝 (L P))
  have H (i:Fin N) (φ:ℕ→ℕ) (hφ:StrictMono φ):∃ ψ:ℕ→ℕ,StrictMono ψ ∧ F i (φ∘ψ):=by
    obtain ⟨P,ψ,hψ,hP,hW⟩:=endo_hilbert_weak_subseq (fun n=>globalPartial (D (φ n)) (u (φ n) i) j) M
      (fun n=>(global_partial_norm _ _ _).trans (hM _ _))
    exact ⟨ψ,hψ,P,hP,hW⟩
  have H' (i:Fin N) (φ ψ:ℕ→ℕ) (hψ:StrictMono ψ) (hF:F i φ):F i (φ∘ψ):=by
    obtain ⟨P,hP,hW⟩:=hF
    exact ⟨P,hP,fun L=>(hW L).comp hψ.tendsto_atTop⟩
  obtain ⟨φ,hφ,hF⟩:=finite_joint_subsequence F H H'
  choose P hP hW using hF
  exact ⟨φ,P,hφ,hP,hW⟩
theorem joint_global_both_weak (D:ℕ→Region 2) {N:ℕ} (u:∀ n,Fin N→H1 (D n))
    (M:ℝ) (hM:∀ n i,‖u n i‖≤M) :
    ∃ (φ:ℕ→ℕ) (P:Fin 2→Fin N→Lp ℝ 2 (volume:Measure (Point 2))),StrictMono φ ∧
      (∀ j i,‖P j i‖≤M) ∧ ∀ j i (L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ),
        Tendsto (fun n=>L (globalPartial (D (φ n)) (u (φ n) i) j)) atTop (𝓝 (L (P j i))) := by
  obtain ⟨ψ,A,hψ,hA,hAw⟩:=joint_global_partial_weak D u 0 M hM
  obtain ⟨χ,B,hχ,hB,hBw⟩:=joint_global_partial_weak (D∘ψ) (fun n=>u (ψ n)) 1 M (fun n i=>hM (ψ n) i)
  let P:Fin 2→Fin N→Lp ℝ 2 (volume:Measure (Point 2)):=![A,B]
  refine ⟨ψ∘χ,P,hψ.comp hχ,fun j i=>?_,fun j i L=>?_⟩
  · fin_cases j
    · exact hA i
    · exact hB i
  · fin_cases j
    · exact (hAw i L).comp hχ.tendsto_atTop
    · exact hBw i L
#print axioms joint_global_partial_weak
#print axioms joint_global_both_weak
end RobinFull
