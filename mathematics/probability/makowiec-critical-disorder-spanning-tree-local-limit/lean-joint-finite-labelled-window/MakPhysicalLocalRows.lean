import MakChartCoverage
open Filter Finset
open scoped Topology
namespace MakWindow

/-- For the literal finite-complete/PWIT coupling, every fixed PWIT row is
eventually in two reserved complete shells of a single unmarked chart.
All cutoff neighbors at both ends can therefore be counted without seeing
unobserved finite-model neighbors. -/
theorem actual_local_rows_chart
    {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (root : ∀ n, Ω→vertexAt n)
    (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (ω : Ω) (e : ∀ n,finiteRelabel n)
    (h : ∀ m, ∀ᶠ n in atTop, originalUnmarkedPatch c root gaps arr S r n ω m (e n))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (R : ℝ) (hFresh : ∀ f,pwCost (gaps ω) f ≠ R) (v : PWVertex) :
    ∃ k, R≤S k ∧ ∀ᶠ n in atTop,
      ∃ a, e n a=v ∧
        ∃ p : (completeCutGraph (c n ω) (S k)).Walk (root n ω) a, p.length+2≤r k ∧
        ∃ q : (pwCostGraph (gaps ω) (S k)).Walk [] v, q.length+2≤r k ∧
        (chartNeighbours (actualFinitePatch c root S r n k ω) a R).map (e n) =
        chartNeighbours (actualLimitPatch gaps arr S r k ω) v R := by
  obtain ⟨s,hs⟩ := pwit_root_reachable_at_finite_cut (gaps ω) v
  obtain ⟨k,hS,hr⟩ := hSchedule (max R s) (v.length+2)
  have hRS := (le_max_left R s).trans hS
  obtain ⟨q,hq⟩ := hs (S k) ((le_max_right R s).trans hS)
  let B := actualLimitPatch gaps arr S r k ω
  have hB (z : PWVertex) (hz : ∃ p : (pwCostGraph (gaps ω) (S k)).Walk [] z,p.length≤r k) :
      z∈B.vertices :=
    (actual_windowBall_iff (pwCostGraph (gaps ω) (S k)) (pwCostGraph_localfinite (gaps ω) (S k) (arr ω)) (r k) [] z).mpr hz
  have hFreshB : ∀ x∈B.vertices, ∀ y∈B.vertices,B.adjacent x y → B.cost x y≠R := by
    intro x _ y _ hadj
    obtain ⟨f,_,hf⟩ := hadj
    exact (pwitCostPatch_read (gaps ω) (arr ω) (S k) (r k) [] x y f hf) ▸ hFresh f
  obtain ⟨δ,hδ,hGap⟩ := uniform_finite_chart_gap B R hFreshB
  refine ⟨k,hRS,?_⟩
  filter_upwards [eventual_chart_match_arbitrary_precision c root gaps arr S r ω e h k hδ] with n hn
  let A := actualFinitePatch c root S r n k ω
  have hqsup : ∀ j∈q.support,j∈B.vertices :=
    fun j hj => hB j (support_bounded_from_root q (r k) (hq.trans_le (by omega)) j hj)
  let hq' : (pwCostGraph (gaps ω) (S k)).Walk (e n (root n ω)) v :=
    q.copy hn.2.symm rfl
  have hq'sup : ∀ j∈hq'.support,j∈B.vertices := by simpa [hq'] using hqsup
  obtain ⟨a,ha,hea,p,hp⟩ := walks_pullback_chart A B (completeCutGraph (c n ω) (S k)) (pwCostGraph (gaps ω) (S k)) (e n) δ hn.1
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hq' hq'sup
  have hp' : p.length=q.length := hp.trans (by simp [hq'])
  have hv : v∈B.vertices := hB v ⟨q,hq.trans_le (by omega)⟩
  refine ⟨a,hea,p,by omega,q,by omega,?_⟩
  rw [←hea]
  apply chart_neighborhood_maps A B (e n) δ R hδ.le hn.1 a ha
  simpa [hea] using hGap v hv
end MakWindow
