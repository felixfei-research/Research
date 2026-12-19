import MakShapeMixture
import MakActualCutBond
open Filter Finset
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer

/-- The actual retained, signed local transfer matrix with zero only in
discarded entries. No missing-bond approximation or independent copy of
the graph is used in this fixed-cut local limit. -/
theorem canonical_cutoff_fiber_entries
    {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (root : ∀ n, Ω→vertexAt n)
    (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (ω : Ω) (e : ∀ n,finiteRelabel n)
    (h : ∀ m, ∀ᶠ n in atTop, originalUnmarkedPatch c root gaps arr S r n ω m (e n))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (R : ℝ) (hFresh : ∀ f,pwCost (gaps ω) f ≠ R)
    (D : ℕ) (b : ℕ→ℝ) (b₀ : ℝ) (hb : Tendsto b atTop (𝓝 b₀))
    (hs : ∀ v,Summable (fun k => Real.exp (-b₀*pwCost (gaps ω) (v,k))))
    (hB : ∀ n,0≤b n) (hX : ∀ n f,0≤c n ω f)
    (hB₀ : 0≤b₀) (hX₀ : ∀ f,0≤pwCost (gaps ω) f)
    {ε : ℝ} (hε : 0<ε) (f j : PWEdge) :
    let N (n : ℕ) := liftNetwork (e n) (physicalDegreeCut (completeConductanceNetwork (c n ω) (b n))
      (completeLow (c n ω) R) (completeInc (c n ω) (b n) R) D)
    let N₀ := physicalDegreeCut (pwNetwork (gaps ω) b₀ hs)
      (fun f => pwCost (gaps ω) f≤R) (pwitInc (gaps ω) b₀ R hs (arr ω)) D
    let T (n : ℕ) := (canonicalFiniteCut (c n ω) (b n) R D (hB n) (hX n)).lift (e n)
    let T₀ := canonicalPWITCut (gaps ω) b₀ R D hs (arr ω) hB₀ hX₀
    Tendsto (fun n => if pwTail f∈(T n).nbr (pwHead f) ∧ pwTail j∈(T n).nbr (pwHead j)
      then ⟪embeddedBond c ω e b f n, vertexResolvent (N n) ε (embeddedBond c ω e b j n)⟫_ℝ else 0)
      atTop (𝓝 (if pwTail f∈T₀.nbr (pwHead f) ∧ pwTail j∈T₀.nbr (pwHead j)
      then ⟪pwitOrientedBond (gaps ω) b₀ f, vertexResolvent N₀ ε
        (pwitOrientedBond (gaps ω) b₀ j)⟫_ℝ else 0)) := by
  let T (n : ℕ) := canonicalFiniteCut (c n ω) (b n) R D (hB n) (hX n)
  let T₀ := canonicalPWITCut (gaps ω) b₀ R D hs (arr ω) hB₀ hX₀
  have hrows i := (actual_retained_rows_tendsto c root gaps arr S r ω e h hSchedule R hFresh
    D b b₀ hb hs (fun n => completeInc (c n ω) (b n) R) (pwitInc (gaps ω) b₀ R hs (arr ω))
    (fun n => complete_inc_mem (c n ω) (b n) R) (pwit_inc_mem (gaps ω) b₀ R hs (arr ω)) T T₀ i).1
  dsimp only
  by_cases hf : pwTail f∈T₀.nbr (pwHead f) ∧ pwTail j∈T₀.nbr (pwHead j)
  · dsimp only [T₀] at hf
    simp only [if_pos hf]
    apply (canonical_cutoff_bond_limit c root gaps arr S r ω e h hSchedule R hFresh D b b₀ hb hs
      hB hX hB₀ hX₀ hε f j).congr'
    filter_upwards [hrows (pwHead f),hrows (pwHead j)] with n hn hn'
    exact (if_pos (by change _ ∈ ((T n).lift (e n)).nbr _ ∧ _ ∈ ((T n).lift (e n)).nbr _
                      rwa [hn,hn'])).symm
  · dsimp only [T₀] at hf
    simp only [if_neg hf]
    apply tendsto_const_nhds.congr'
    filter_upwards [hrows (pwHead f),hrows (pwHead j)] with n hn hn'
    exact (if_neg (by change ¬(_ ∈ ((T n).lift (e n)).nbr _ ∧ _ ∈ ((T n).lift (e n)).nbr _)
                      rwa [hn,hn'])).symm
end MakWindow
