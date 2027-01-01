import RobinDivergentPairCompact
import RobinBoundedThinFluxLimit
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 1100000
def globalPartial (D:Region 2) (u:H1 D) (i:Fin 2):Lp ℝ 2 (volume:Measure (Point 2)):=
  zeroExtendLp D (partialMap D.carrier i u.val)
theorem global_partial_norm (D:Region 2) (u:H1 D) (i:Fin 2):‖globalPartial D u i‖≤‖u‖:=
  (zero_extend_norm D _).trans_le (H1_partial_norm_le D u i)
theorem joint_global_axial_weak (D:ℕ→Region 2) {N:ℕ} (u:∀ n,Fin N→H1 (D n))
    (M:ℝ) (hM:∀ n i,‖u n i‖≤M) :
    ∃ (φ:ℕ→ℕ) (P:Fin N→Lp ℝ 2 (volume:Measure (Point 2))),StrictMono φ ∧
      (∀ i,‖P i‖≤M) ∧ ∀ i (L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ),
        Tendsto (fun n=>L (globalPartial (D (φ n)) (u (φ n) i) 0)) atTop (𝓝 (L (P i))) := by
  let F (i:Fin N) (φ:ℕ→ℕ):Prop:=∃ P:Lp ℝ 2 (volume:Measure (Point 2)),‖P‖≤M ∧
    ∀ L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ,Tendsto (fun n=>L (globalPartial (D (φ n)) (u (φ n) i) 0)) atTop (𝓝 (L P))
  have H (i:Fin N) (φ:ℕ→ℕ) (hφ:StrictMono φ):∃ ψ:ℕ→ℕ,StrictMono ψ ∧ F i (φ∘ψ):=by
    obtain ⟨P,ψ,hψ,hP,hW⟩:=endo_hilbert_weak_subseq (fun n=>globalPartial (D (φ n)) (u (φ n) i) 0) M
      (fun n=>(global_partial_norm _ _ _).trans (hM _ _))
    exact ⟨ψ,hψ,P,hP,hW⟩
  have H' (i:Fin N) (φ ψ:ℕ→ℕ) (hψ:StrictMono ψ) (hF:F i φ):F i (φ∘ψ):=by
    obtain ⟨P,hP,hW⟩:=hF
    exact ⟨P,hP,fun L=>(hW L).comp hψ.tendsto_atTop⟩
  obtain ⟨φ,hφ,hF⟩:=finite_joint_subsequence F H H'
  choose P hP hW using hF
  exact ⟨φ,P,hφ,hP,hW⟩
#print axioms global_partial_norm
#print axioms joint_global_axial_weak
end RobinFull
