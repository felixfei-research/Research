import GarrigueClosedGraphEnergyLimit

noncomputable section
open scoped InnerProductSpace Topology BigOperators
open Filter
namespace GarrigueFull
variable {H V K I:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype I]

def pureEnergyData (T:V→L[ℂ] H) (p:ℕ→V) (F:V→ℝ) (B:ℝ) : Prop :=
  ∃ v:V,∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>T (p (φ n))) atTop (𝓝 (T v)) ∧ F v≤B

theorem pureEnergyData_of_compact (T:V→L[ℂ] H) (hT:Function.Injective T)
    (p:ℕ→V) (M:ℝ) (hM:0≤M) (hNorm:∀ n,‖p n‖≤M)
    (F:I→V→L[ℂ] K) (B:ℝ) (hB:0≤B) (hE:∀ n,(∑ i:I,‖F i (p n)‖^2)≤B)
    (hCompact:∃ u:H,∃ φ:ℕ→ℕ,StrictMono φ∧Tendsto (fun n=>T (p (φ n))) atTop (𝓝 u)) :
    pureEnergyData T p (fun z=>∑ i:I,‖F i z‖^2) B := by
  obtain ⟨u,φ,hφ,hU⟩:=hCompact
  obtain ⟨v,hv,hvN⟩:=bounded_graph_limit_mem T (fun n=>p (φ n)) u M hM (fun n=>hNorm (φ n)) hU
  have hTV:Tendsto (fun n=>T (p (φ n))) atTop (𝓝 (T v)):=hv.symm ▸ hU
  exact ⟨v,φ,hφ,hTV,bounded_graph_energy_limit T hT (fun n=>p (φ n)) v M hM
    (fun n=>hNorm (φ n)) hvN hTV F B hB (fun n=>hE (φ n))⟩

theorem pureEnergyData_finalize (T:V→L[ℂ] H) (p:ℕ→V) (F:V→ℝ) (B:ℝ) (h:pureEnergyData T p F B)
    (P:V→Prop) (hP:∀ v:V,∀ φ:ℕ→ℕ,StrictMono φ→Tendsto (fun n=>T (p (φ n))) atTop (𝓝 (T v))→P v) :
    ∃ v:V,P v∧F v≤B := by
  obtain ⟨v,φ,hφ,hT,hE⟩:=h
  exact ⟨v,hP v φ hφ hT,hE⟩

#print axioms pureEnergyData_of_compact
#print axioms pureEnergyData_finalize
end GarrigueFull
