import MakFullSampledBallTransfer
import MakActualLimitDegree
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def finiteSampledView (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ) (T : ∀ n,Ω→SimpleGraph (vertexAt n))
    (e : ∀ n,Ω→finiteRelabel n) (he : ∀ n ω,e n ω (o n ω)=[]) (n : ℕ) :
    SampledNetworkView Ω (vertexAt n) (Sym2 (vertexAt n)) where
  N ω := completeConductanceNetwork (c n ω) (b n)
  label := c n
  marks := treeMark (T n)
  o := o n
  code := e n
  codeRoot := he n
  pairCost ω q := embeddedPairCost c ω (fun j => e j ω) q.1 q.2 n

noncomputable def pwitSampledView (g : Ω→PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (m : Ω→PWEdge→Bool) : SampledNetworkView Ω PWVertex PWEdge where
  N ω := pwNetwork (g ω) b₀ (hs ω)
  label ω := pwCost (g ω)
  marks := m
  o _ := []
  code _ := Function.Embedding.refl _
  codeRoot _ := rfl
  pairCost ω q := pwCost (g ω) (realPWITBond q)

theorem finite_sampled_graph_cut_edge
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ)
    (T : ∀ n,Ω→SimpleGraph (vertexAt n))
    (e : ∀ n,Ω→finiteRelabel n) (he : ∀ n ω,e n ω (o n ω)=[])
    (n : ℕ) (ω : Ω) (S : ℝ) (x y : vertexAt n) :
    let X := finiteSampledView c o b T e he n
    sampledCutAdj (X.N ω) (X.label ω) (X.marks ω) S x y→ (completeCutGraph (c n ω) S).Adj x y := by
  classical
  dsimp only
  rintro ⟨f,hf,hm,hS⟩
  have hE := (complete_joins (c n ω) (b n) x y f).mp ((endpoints_iff_joins _ _ _ _).mp hf)
  refine ⟨?_,hE ▸ hS⟩
  rintro rfl
  have hIn : s(x,x)∈(T n ω).edgeSet := by
    have ht : treeMark (T n) ω s(x,x)=true := hE ▸ hm
    simpa [treeMark] using ht
  exact (T n ω).loopless x ((SimpleGraph.mem_edgeSet _).mp hIn)

noncomputable def finiteSampledCutChart
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ)
    (T : ∀ n,Ω→SimpleGraph (vertexAt n))
    (e : ∀ n,Ω→finiteRelabel n) (he : ∀ n ω,e n ω (o n ω)=[])
    (r S n : ℕ) (ω : Ω) :
    (finiteSampledView c o b T e he n).CutChart r S ω := by
  classical
  let X := finiteSampledView c o b T e he n
  let A := completeCostPatch (c n ω) S r (o n ω)
  have hCut := finite_sampled_graph_cut_edge c o b T e he n ω S
  have hdiag (a : vertexAt n) : treeMark (T n) ω s(a,a)=false := by
    simp [treeMark]
  refine ⟨A,mem_walkBall.mpr ⟨.nil,by simp⟩,?_,fun i =>
    treeMark (T n) ω (completeFiberEdge A (e n ω) (o n ω) i.val),?_,hCut⟩
  · intro j hj a ha
    apply mem_walkBall.mpr
    obtain ⟨w,hw⟩ := (near_graph_walk_iff _ _ _ _).mp (ha.mono_rel hCut)
    exact ⟨w,hw.trans hj⟩
  · intro a ha z hz
    exact complete_sampled_chart_adj (c n ω) (b n) S r (o n ω) (e n ω)
      (treeMark (T n) ω) hdiag a z ha hz

noncomputable def pwitSampledCutChart (g : Ω→PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (m : Ω→PWEdge→Bool) (r S : ℕ) (ω : Ω) :
    (pwitSampledView g b₀ hs m).CutChart r S ω := by
  classical
  let Y := pwitSampledView g b₀ hs m
  let A := pwitCostPatch (g ω) (arr ω) S r []
  have hC (x y) : sampledCutAdj (Y.N ω) (Y.label ω) (Y.marks ω) S x y →
      (pwCostGraph (g ω) S).Adj x y := by
    rintro ⟨f,hf,hm,hL⟩
    exact ⟨f,hL,(endpoints_iff_joins _ _ _ _).mp hf⟩
  refine ⟨A,(actual_windowBall_iff _ (pwCostGraph_localfinite _ _ (arr ω)) _ _ _).mpr
    ⟨.nil,by simp⟩,?_,fun i => m ω (realPWITBond i.val),?_,hC⟩
  · intro j hj a ha
    apply (actual_windowBall_iff _ (pwCostGraph_localfinite _ _ (arr ω)) _ _ _).mpr
    obtain ⟨w,hw⟩ := (near_graph_walk_iff _ _ _ _).mp (ha.mono_rel hC)
    exact ⟨w,hw.trans hj⟩
  · intro a ha z hz
    exact pwit_sampled_chart_adj (g ω) b₀ S r (arr ω) (hs ω) (m ω) a z ha hz

end MakWindow
