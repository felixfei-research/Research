import RobinStripLimitData
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RobinFull
theorem compact_interval_trim (J S:Set ℝ) (hJ:IsOpen J) (hC:Convex ℝ J) (h0:0∈J) (hK:IsCompact S) (hS:S⊆J):
    ∃ l t δ:ℝ,l<t ∧ 0<δ ∧ S⊆Ioo l t ∧ Icc (l-δ) (t+δ)⊆J := by
  let T:=insert 0 S
  have hT:IsCompact T:=hK.insert 0
  have hTJ:T⊆J:=insert_subset h0 hS
  have hn:T.Nonempty:=⟨0,mem_insert _ _⟩
  obtain ⟨u,hu,huL⟩:=hT.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨v,hv,hvL⟩:=hT.exists_isMaxOn hn continuous_id.continuousOn
  obtain ⟨d,hd,hdu⟩:=Metric.isOpen_iff.mp hJ u (hTJ hu)
  obtain ⟨e,he,hdv⟩:=Metric.isOpen_iff.mp hJ v (hTJ hv)
  let δ:=min d e/4
  have hδ:0<δ:=by unfold δ;positivity
  have hdδ:2*δ<d:=by unfold δ;have H:=min_le_left d e;linarith
  have heδ:2*δ<e:=by unfold δ;have H:=min_le_right d e;linarith
  have huv:u≤v:=huL hv
  refine ⟨u-δ,v+δ,δ,by linarith,hδ,?_,?_⟩
  · intro x hx
    have hxt:x∈T:=mem_insert_of_mem _ hx
    have H1:u≤x:=huL hxt
    have H2:x≤v:=hvL hxt
    exact ⟨by linarith,by linarith⟩
  · apply hC.ordConnected.out
    · apply hdu;rw [mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · apply hdv;rw [mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
#print axioms compact_interval_trim
end RobinFull
