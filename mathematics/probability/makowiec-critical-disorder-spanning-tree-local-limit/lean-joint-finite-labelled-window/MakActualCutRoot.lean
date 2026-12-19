import MakCanonicalCutLimit
import MakDependentEq3
open Filter Finset
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer

theorem canonical_cutoff_root_limit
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
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => rootDiagonal (physicalDegreeCut (completeConductanceNetwork (c n ω) (b n))
      (completeLow (c n ω) R) (completeInc (c n ω) (b n) R) D) ε (root n ω))
      atTop (𝓝 (rootDiagonal (physicalDegreeCut (pwNetwork (gaps ω) b₀ hs)
        (fun f => pwCost (gaps ω) f≤R) (pwitInc (gaps ω) b₀ R hs (arr ω)) D) ε [])) := by
  let T (n : ℕ) := (canonicalFiniteCut (c n ω) (b n) R D (hB n) (hX n)).lift (e n)
  let T₀ := canonicalPWITCut (gaps ω) b₀ R D hs (arr ω) hB₀ hX₀
  have hn : Nontrivial (L2 PWVertex) := by
    use vertexDelta [], 0
    intro hh
    have h := congrArg (fun x : L2 PWVertex => x []) hh
    simpa [vertexDelta,lp.single_apply,Pi.single_apply] using h
  letI := hn
  have hlim := bounded_root_resolvent_tendsto (V := PWVertex)
    (fun n => (T n).asConductance) T₀.asConductance D (fun _ => rfl) rfl hε []
    (fun j => canonical_physical_powers c root gaps arr S r ω e h hSchedule R hFresh D b b₀ hb hs
      hB hX hB₀ hX₀ hε j [] (fun _ => vertexDelta []) (vertexDelta []) (fun _ => tendsto_const_nhds))
  simp only [rootDiagonal,edge_basis_pairing,T₀.resolvent_graph_eq hε] 
  apply hlim.congr'
  filter_upwards [h 0] with n hn
  have hr : e n (root n ω)=[] := hn.1
  change ((T n).asConductance.resolvent hε (vertexDelta [])) [] =
    (vertexResolvent _ ε (vertexDelta (root n ω))) (root n ω)
  rw [←(T n).resolvent_graph_eq hε,←hr]
  simpa only [edge_basis_pairing] using root_mass_embed (e n) _ hε (root n ω)
end MakWindow
