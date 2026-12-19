import MakSignInvariant
open Filter Finset
open scoped Topology
namespace MakWindow

noncomputable def embeddedPairCost
    {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (ω : Ω) (e : ∀ n,finiteRelabel n)
    (u v : PWVertex) (n : ℕ) : ℝ := by
  classical
  exact if he : ∃ a z : vertexAt n,e n a=u ∧ e n z=v
    then c n ω s(he.choose,he.choose_spec.choose) else 0

theorem embedded_pair_cost_read {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ)
    (ω : Ω) (e : ∀ n,finiteRelabel n) (u v : PWVertex)
    (n : ℕ) (a z : vertexAt n) (hu : e n a=u) (hv : e n z=v) :
    embeddedPairCost c ω e u v n = c n ω s(a,z) := by
  classical
  have he : ∃ i j : vertexAt n,e n i=u ∧ e n j=v := ⟨a,z,hu,hv⟩
  unfold embeddedPairCost
  rw [dif_pos he]
  exact congrArg (fun p : vertexAt n×vertexAt n => c n ω (Sym2.mk p))
    (Prod.ext ((e n).injective (he.choose_spec.choose_spec.1.trans hu.symm))
      ((e n).injective (he.choose_spec.choose_spec.2.trans hv.symm)))

theorem actual_bond_label_convergence
    {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (root : ∀ n, Ω→vertexAt n)
    (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (ω : Ω) (e : ∀ n,finiteRelabel n)
    (h : ∀ m, ∀ᶠ n in atTop, originalUnmarkedPatch c root gaps arr S r n ω m (e n))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (f : PWEdge) :
    (∀ᶠ n in atTop, ∃ a z : vertexAt n,e n a=pwHead f ∧ e n z=pwTail f) ∧
    Tendsto (embeddedPairCost c ω e (pwHead f) (pwTail f)) atTop (𝓝 (pwCost (gaps ω) f)) := by
  obtain ⟨s,hs⟩ := pwit_root_reachable_at_finite_cut (gaps ω) (pwHead f)
  obtain ⟨s',hs'⟩ := pwit_root_reachable_at_finite_cut (gaps ω) (pwTail f)
  obtain ⟨k,hk,hr⟩ := hSchedule (max (max s s') (pwCost (gaps ω) f))
    (max (pwHead f).length (pwTail f).length)
  let B := actualLimitPatch gaps arr S r k ω
  obtain ⟨p,hp⟩ := hs (S k) ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
  obtain ⟨q,hq⟩ := hs' (S k) ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  have hp' : pwHead f∈B.vertices :=
    (actual_windowBall_iff _ (pwCostGraph_localfinite (gaps ω) (S k) (arr ω)) _ _ _).mpr
      ⟨p,hp.trans_le ((le_max_left _ _).trans hr)⟩
  have hq' : pwTail f∈B.vertices :=
    (actual_windowBall_iff _ (pwCostGraph_localfinite (gaps ω) (S k) (arr ω)) _ _ _).mpr
      ⟨q,hq.trans_le ((le_max_right _ _).trans hr)⟩
  have hadd : B.adjacent (pwHead f) (pwTail f) := ⟨f,(le_max_right _ _).trans hk,Or.inl ⟨rfl,rfl⟩⟩
  have hLabel : ∀ δ>(0:ℝ), ∀ᶠ n in atTop, (∃ a z : vertexAt n,e n a=pwHead f ∧ e n z=pwTail f) ∧
        |embeddedPairCost c ω e (pwHead f) (pwTail f) n-pwCost (gaps ω) f|≤δ := by
    intro δ hd
    filter_upwards [eventual_chart_match_arbitrary_precision c root gaps arr S r ω e h k hd] with n hn
    obtain ⟨a,ha,hea⟩ := (hn.1.1 _).mp hp'
    obtain ⟨z,hz,hez⟩ := (hn.1.1 _).mp hq'
    refine ⟨⟨a,z,hea,hez⟩,?_⟩
    have had : B.adjacent (e n a) (e n z) := by simpa [hea,hez] using hadd
    have hA := (hn.1.2 a ha z hz).1.mpr had
    have hcost := (hn.1.2 a ha z hz).2 hA
    rw [embedded_pair_cost_read c ω e _ _ n a z hea hez]
    have heq : B.cost (pwHead f) (pwTail f) = pwCost (gaps ω) f :=
      pwitCostPatch_read (gaps ω) (arr ω) (S k) (r k) [] _ _ f (Or.inl ⟨rfl,rfl⟩)
    simpa [actualFinitePatch,completeCostPatch,hea,hez,← show (actualLimitPatch gaps arr S r k ω).cost (pwHead f) (pwTail f) = pwCost (gaps ω) f from heq] using hcost
  refine ⟨(hLabel 1 (by norm_num)).mono fun _ hh => hh.1,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hLabel (δ/2) (half_pos hδ)] with n hn
  exact hn.2.trans_lt (half_lt_self hδ)
end MakWindow
