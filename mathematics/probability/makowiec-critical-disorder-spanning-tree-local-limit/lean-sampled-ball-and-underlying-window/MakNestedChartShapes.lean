import MakActualSampledLimit
open Finset Filter
open scoped Topology
namespace MakWindow
open WiredTransfer
variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Encodable W]

theorem chart_shape_subset_of_patch (A B : CostPatch V) (e : V↪W)
    (hV : A.vertices⊆B.vertices) (hA : ∀ a c,A.adjacent a c→B.adjacent a c) :
    chartBondPairs A e⊆chartBondPairs B e := by
  intro z hz
  obtain ⟨a,ha,c,hc,h₁,h₂,hg,hn⟩ := (chartBondPairs_mem A e z).mp hz
  exact (chartBondPairs_mem B e z).mpr ⟨a,hV ha,c,hV hc,h₁,h₂,hA a c hg,hn⟩

theorem complete_nested_cost_charts [Fintype V] (x : Sym2 V→ℝ) (o : V) (e : V↪W)
    {a b : ℝ} (h : a≤b) {j r : ℕ} (hj : j≤r) :
    chartBondPairs (completeCostPatch x a j o) e⊆chartBondPairs (completeCostPatch x b r o) e := by
  have hA (a' c : V) : (completeCutGraph x a).Adj a' c → (completeCutGraph x b).Adj a' c :=
    fun hA => ⟨hA.1,hA.2.trans h⟩
  apply chart_shape_subset_of_patch _ _ _ _ hA
  intro v hv
  apply mem_walkBall.mpr
  have hp := (near_graph_walk_iff _ _ _ _).mpr (mem_walkBall.mp hv)
  obtain ⟨w,hw⟩ := (near_graph_walk_iff _ _ _ _).mp (hp.mono_rel hA)
  exact ⟨w,hw.trans hj⟩

theorem pwit_nested_cost_charts (g : PWVertex→ℕ→ℝ)
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop)
    (o : PWVertex) (e : PWVertex↪W)
    {a b : ℝ} (h : a≤b) {j r : ℕ} (hj : j≤r) :
    chartBondPairs (pwitCostPatch g arr a j o) e⊆chartBondPairs (pwitCostPatch g arr b r o) e := by
  have hA (a' c : PWVertex) : (pwCostGraph g a).Adj a' c→(pwCostGraph g b).Adj a' c := by
    rintro ⟨f,hf,he⟩
    exact ⟨f,hf.trans h,he⟩
  apply chart_shape_subset_of_patch _ _ _ _ hA
  intro v hv
  apply (actual_windowBall_iff _ (pwCostGraph_localfinite g b arr) _ _ _).mpr
  have hp := (near_graph_walk_iff _ _ _ _).mpr
    ((actual_windowBall_iff _ (pwCostGraph_localfinite g a arr) _ _ _).mp hv)
  obtain ⟨w,hw⟩ := (near_graph_walk_iff _ _ _ _).mp (hp.mono_rel hA)
  exact ⟨w,hw.trans hj⟩

theorem complete_nested_slots_agree [Fintype V] (A B : CostPatch V) (e : V↪PWVertex) (o : V)
    (z : PWVertex×PWVertex) (ha : z∈chartBondPairs A e) (hb : z∈chartBondPairs B e) :
    completeFiberEdge A e o z = completeFiberEdge B e o z := by
  simp [completeFiberEdge,ha,hb]

end MakWindow
