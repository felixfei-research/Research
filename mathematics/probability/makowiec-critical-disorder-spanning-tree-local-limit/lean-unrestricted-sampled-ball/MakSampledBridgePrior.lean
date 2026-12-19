import MakActualSampledLimit
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

theorem finite_sampled_cut_mark_reads_original
    (μ : Measure Ω) (n : ℕ) (c : Ω→Sym2 (vertexAt n)→ℝ) (o : Ω→vertexAt n)
    (b : ℝ) (hb : 0≤b) (hX : ∀ ω f,0≤c ω f)
    (hc : ∀ f,Measurable (fun ω => c ω f)) (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (e : Ω→finiteRelabel n) (he : Measurable e) (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin)
    (m : Ω→Sym2 (vertexAt n)→Bool) (ω : Ω) :
    let A := completeCostPatch (c ω) S r (o ω)
    let Q := chartBondPairs A (e ω)
    let F := finitePhysicalFiber μ n c o b hb hX hc ho e he S r Rmin hS Q
    optionalMark F.choices m ω =
      (fun i : FiberIndex Q => m ω (completeFiberEdge A (e ω) (o ω) i.val)) := by
  classical
  dsimp only
  let A := completeCostPatch (c ω) S r (o ω)
  let Q := chartBondPairs A (e ω)
  let F := finitePhysicalFiber μ n c o b hb hX hc ho e he S r Rmin hS Q
  have hω : ω∈F.active := rfl
  obtain ⟨l,hl,hr⟩ := F.choose_in ω hω
  funext i
  change optionalMark F.choices m ω i = _
  rw [optionalMark,hl]
  change m ω (l i) = _
  rw [hr]
  rfl

theorem pwit_sampled_cut_mark_reads_original
    (μ : Measure Ω) (g : Ω→PWVertex→ℕ→ℝ) (b : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b*pwCost (g ω) (v,k))))
    (hb : 0≤b) (hX : ∀ ω f,0≤pwCost (g ω) f)
    (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin) (m : Ω→PWEdge→Bool) (ω : Ω) :
    let Q := chartBondPairs (pwitCostPatch (g ω) (arr ω) S r []) (Function.Embedding.refl _)
    let G := pwitPhysicalFiber μ g b arr hs hb hX hg S r Rmin hS Q
    optionalMark G.choices m ω = (fun i : FiberIndex Q => m ω (realPWITBond i.val)) := by
  classical
  dsimp only
  let Q := chartBondPairs (pwitCostPatch (g ω) (arr ω) S r []) (Function.Embedding.refl _)
  let G := pwitPhysicalFiber μ g b arr hs hb hX hg S r Rmin hS Q
  have hω : ω∈G.active := rfl
  obtain ⟨l,hl,hr⟩ := G.choose_in ω hω
  funext i
  change optionalMark G.choices m ω i = _
  rw [optionalMark,hl]
  change m ω (l i) = _
  rw [hr]
  congr 1
  change (if _ then _ else _) = _
  exact if_pos hω
end MakWindow
