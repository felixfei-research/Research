import MakFullPairTransfer
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def finiteUnderlying (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (o : ∀ n,Ω→vertexAt n) (e : ∀ n,Ω→finiteRelabel n) (a : ℝ) (h n : ℕ) (ω : Ω) : BondShape :=
  chartBondPairs (completeCostPatch (c n ω) a h (o n ω)) (e n ω)

noncomputable def pwitUnderlying (g : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (a : ℝ) (h : ℕ) (ω : Ω) : BondShape :=
  chartBondPairs (pwitCostPatch (g ω) (arr ω) a h []) (Function.Embedding.refl _)

noncomputable def finiteUnderlyingMark (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (o : ∀ n,Ω→vertexAt n) (e : ∀ n,Ω→finiteRelabel n) (T : ∀ n,Ω→SimpleGraph (vertexAt n))
    (a : ℝ) (h n : ℕ) (ω : Ω) (i : FiberIndex (finiteUnderlying c o e a h n ω)) : Bool :=
  treeMark (T n) ω (completeFiberEdge (completeCostPatch (c n ω) a h (o n ω)) (e n ω) (o n ω) i.val)

theorem actual_finite_pair_cut_test
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ)
    (o : ∀ n,Ω→vertexAt n) (e : ∀ n,Ω→finiteRelabel n) (T : ∀ n,Ω→SimpleGraph (vertexAt n))
    (b : ℕ→ℝ) (he : ∀ n ω,e n ω (o n ω)=[])
    (a : ℝ) (h r R S n : ℕ) (ha : a≤S) (hr : r≤R) (hh : h≤R) (ω : Ω)
    (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ) :
    let X := finiteSampledView c o b T e he n
    let A := finiteSampledCutChart c o b T e he R S n ω
    let P := finiteUnderlying c o e a h n ω
    pairedSampledTest r Ψ (chartBondPairs A.A (e n ω)) P (fun i => X.pairCost ω i.val) A.marks =
      (A.weaken X hr).test X (fun U x => Ψ U P x (fun i => X.pairCost ω i.val)
        (finiteUnderlyingMark c o e T a h n ω)) := by
  classical
  dsimp only
  let X := finiteSampledView c o b T e he n
  let A := finiteSampledCutChart c o b T e he R S n ω
  let P := finiteUnderlying c o e a h n ω
  let Q := chartBondPairs A.A (e n ω)
  let m (q : BondShape) (i : FiberIndex q) :=
    treeMark (T n) ω (completeFiberEdge (completeCostPatch (c n ω) S R (o n ω)) (e n ω) (o n ω) i.val)
  have hP : P⊆Q := complete_nested_cost_charts (c n ω) (o n ω) (e n ω) ha hh
  change pairedSampledTest r Ψ Q P (fun i => X.pairCost ω i.val) (m Q) = _
  unfold pairedSampledTest
  rw [nested_projected_costs P Q _ hP]
  have hM : restrictChartVector false P Q (m Q) = finiteUnderlyingMark c o e T a h n ω :=
    finite_nested_projected_marks _ _ (e n ω) (o n ω) (treeMark (T n) ω) hP
  rw [hM]
  rfl

theorem actual_pwit_pair_cut_test
    (g : Ω→PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (m : Ω→PWEdge→Bool) (a : ℝ) (h r R S : ℕ) (ha : a≤S) (hr : r≤R) (hh : h≤R) (ω : Ω)
    (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ) :
    let Y := pwitSampledView g b₀ hs m
    let A := pwitSampledCutChart g b₀ hs arr m R S ω
    let P := pwitUnderlying g arr a h ω
    pairedSampledTest r Ψ (chartBondPairs A.A (Function.Embedding.refl _)) P (fun i => Y.pairCost ω i.val) A.marks =
      (A.weaken Y hr).test Y (fun U x => Ψ U P x (fun i => Y.pairCost ω i.val)
        (pwitWindowMark m P ω)) := by
  classical
  dsimp only
  let Y := pwitSampledView g b₀ hs m
  let A := pwitSampledCutChart g b₀ hs arr m R S ω
  let P := pwitUnderlying g arr a h ω
  let Q := chartBondPairs A.A (Function.Embedding.refl _)
  have hP : P⊆Q := pwit_nested_cost_charts (g ω) (arr ω) [] (Function.Embedding.refl _) ha hh
  change pairedSampledTest r Ψ Q P (fun i => Y.pairCost ω i.val) (pwitWindowMark m Q ω)=_
  unfold pairedSampledTest
  rw [nested_projected_costs P Q _ hP]
  have hM : restrictChartVector false P Q (pwitWindowMark m Q ω) = pwitWindowMark m P ω :=
    pwit_nested_projected_marks P Q (m ω) hP
  rw [hM]
  rfl

end MakWindow
