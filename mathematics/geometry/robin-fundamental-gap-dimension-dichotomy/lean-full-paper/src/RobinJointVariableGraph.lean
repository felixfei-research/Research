import RobinFiniteSubsequence
import RobinVariableWeakLift
noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem joint_variable_graph_compact (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {N : ℕ} (u : ∀ n,Fin N→H1 (D n)) (M : ℝ) (hM : ∀ n i,‖u n i‖≤M) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∃ v : Fin N→BulkGraph A.carrier,
      (∀ i,‖v i‖≤M) ∧
      (∀ i (L : BulkGraph A.carrier→L[ℝ]ℝ),
        Tendsto (fun n=>L (ambientGraph (D (φ n)) A (u (φ n) i))) atTop (𝓝 (L (v i)))) ∧
      (∀ i,Tendsto (fun n=>massMap A.carrier (ambientGraph (D (φ n)) A (u (φ n) i))) atTop (𝓝 (massMap A.carrier (v i)))) := by
  let P (i : Fin N) (φ : ℕ→ℕ) : Prop := ∃ v : BulkGraph A.carrier, ‖v‖≤M ∧
    (∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientGraph (D (φ n)) A (u (φ n) i))) atTop (𝓝 (L v))) ∧
    Tendsto (fun n=>massMap A.carrier (ambientGraph (D (φ n)) A (u (φ n) i))) atTop (𝓝 (massMap A.carrier v))
  have h1 (i : Fin N) (φ : ℕ→ℕ) (hφ : StrictMono φ) : ∃ ψ : ℕ→ℕ,StrictMono ψ ∧ P i (φ ∘ ψ) := by
    have hd : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D (φ n)) z) atTop (𝓝 (ambientIndicator K z)) :=
      hD.mono fun z hz=>hz.comp hφ.tendsto_atTop
    obtain ⟨v,ψ,hψ,hv,hw,hm⟩ := variable_graph_compact A (D ∘ φ) K (fun n=>hDA (φ n)) hr hR
      (fun n=>hb (φ n)) (fun n=>hRadius (φ n)) hd (fun n=>u (φ n) i) M (fun n=>hM (φ n) i)
    exact ⟨ψ,hψ,v,hv,hw,hm⟩
  have h2 (i : Fin N) (φ ψ : ℕ→ℕ) (hψ : StrictMono ψ) (hi : P i φ) : P i (φ ∘ ψ) := by
    obtain ⟨v,hv,hw,hm⟩:=hi
    exact ⟨v,hv,fun L=>(hw L).comp hψ.tendsto_atTop,hm.comp hψ.tendsto_atTop⟩
  obtain ⟨φ,hφ,hp⟩:=finite_joint_subsequence P h1 h2
  choose v hv hw hm using hp
  exact ⟨φ,hφ,v,hv,hw,hm⟩
#print axioms joint_variable_graph_compact
end RobinFull
