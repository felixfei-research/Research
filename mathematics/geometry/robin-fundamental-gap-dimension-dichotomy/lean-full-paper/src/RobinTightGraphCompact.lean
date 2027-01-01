import RobinLocalGraphCompact
import RobinCountableSubsequence
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1700000
variable {dim : ℕ}
def globalH1Mass (D:Region dim) (u:H1 D):Lp ℝ 2 (volume:Measure (Point dim)):=zeroExtendLp D (H1Mass D u)
def truncatedH1Mass (D:Region dim) (c:Point dim) {R:ℝ} (hc:c∈D.carrier) (hR:0<R) (u:H1 D):Lp ℝ 2 (volume:Measure (Point dim)):=
  let B:=ballRestrictRegion D c R hc hR
  globalH1Mass B (restrictH1 B D inter_subset_left u)
theorem tight_graph_compact (D:ℕ→Region dim) (c:Point dim) {r:ℝ}
    (hr:0<r) (hb:∀ n,ball c r⊆(D n).carrier)
    {N:ℕ} (u:∀ n,Fin N→H1 (D n)) (M:ℝ) (hM:∀ n i,‖u n i‖≤M)
    (hT:∀ ε:ℝ,0<ε→∃ k:ℕ,∀ n i,
      dist (globalH1Mass (D n) (u n i)) (truncatedH1Mass (D n) c (hb n (mem_ball_self hr)) (show 0<r+k by positivity) (u n i))≤ε) :
    ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∀ i,∃ v:Lp ℝ 2 (volume:Measure (Point dim)),
      Tendsto (fun n=>globalH1Mass (D (φ n)) (u (φ n) i)) atTop (𝓝 v) := by
  let F (k n:ℕ) (i:Fin N):=truncatedH1Mass (D n) c (hb n (mem_ball_self hr)) (show 0<r+k by positivity) (u n i)
  let P (k:ℕ) (φ:ℕ→ℕ):Prop:=∀ i,∃ v:Lp ℝ 2 (volume:Measure (Point dim)),Tendsto (fun n=>F k (φ n) i) atTop (𝓝 v)
  have hStep (k:ℕ) (φ:ℕ→ℕ) (hφ:StrictMono φ) :∃ ψ:ℕ→ℕ,StrictMono ψ ∧ P k (φ∘ψ) := by
    obtain ⟨ψ,hψ,hv⟩:=local_graph_compact (D∘φ) c hr (R:=r+k) (by exact le_add_of_nonneg_right (Nat.cast_nonneg _)) 
      (fun n=>hb (φ n)) (fun n=>u (φ n)) M (fun n i=>hM (φ n) i)
    exact ⟨ψ,hψ,hv⟩
  have hHer (k:ℕ) (φ ψ:ℕ→ℕ) (hψ:StrictMono ψ) (hP:P k φ) :P k (φ∘ψ) := by
    intro i
    obtain ⟨v,hv⟩:=hP i
    exact ⟨v,hv.comp hψ.tendsto_atTop⟩
  obtain ⟨φ,hφ,hP⟩:=countable_joint_subsequence P hStep hHer
  refine ⟨φ,hφ,fun i=>?_⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k,hk⟩:=hT (ε/4) (by positivity)
  obtain ⟨v,hv⟩:=hP k i
  obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hv (ε/4) (by positivity)
  refine ⟨m+(k+1),fun a ha b hb'=>?_⟩
  have ha':m≤a-(k+1):=by omega
  have hb'':m≤b-(k+1):=by omega
  have hA:=hm (a-(k+1)) ha'
  have hB:=hm (b-(k+1)) hb''
  have hEA:a-(k+1)+(k+1)=a:=by omega
  have hEB:b-(k+1)+(k+1)=b:=by omega
  dsimp only at hA hB
  rw [hEA] at hA
  rw [hEB] at hB
  let U (n:ℕ):=globalH1Mass (D (φ n)) (u (φ n) i)
  have H:dist (U a) (U b)≤dist (U a) (F k (φ a) i)+
      (dist (F k (φ a) i) v+(dist v (F k (φ b) i)+dist (F k (φ b) i) (U b))) :=
    (dist_triangle _ _ _).trans (add_le_add_left ((dist_triangle _ v _).trans
      (add_le_add_left (dist_triangle _ _ _) _)) _)
  rw [dist_comm v (F k (φ b) i),dist_comm (F k (φ b) i) (U b)] at H
  exact H.trans_lt (by dsimp [U,F] at *;linarith [hk (φ a) i,hk (φ b) i])
#print axioms tight_graph_compact
end RobinFull
