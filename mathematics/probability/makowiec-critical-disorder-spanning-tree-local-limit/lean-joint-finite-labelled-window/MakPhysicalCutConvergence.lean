import MakActualMatchingChart
open Filter Finset
open scoped Topology
namespace MakWindow
open WiredTransfer (Network)

theorem actual_retained_rows_tendsto
    {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (root : ∀ n, Ω→vertexAt n)
    (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (ω : Ω) (e : ∀ n,finiteRelabel n)
    (h : ∀ m, ∀ᶠ n in atTop, originalUnmarkedPatch c root gaps arr S r n ω m (e n))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (R : ℝ) (hFresh : ∀ f,pwCost (gaps ω) f ≠ R)
    (D : ℕ) (b : ℕ→ℝ) (b₀ : ℝ) (hb : Tendsto b atTop (𝓝 b₀))
    (hs : ∀ v,Summable (fun k => Real.exp (-b₀*pwCost (gaps ω) (v,k))))
    (inc : ∀ n, vertexAt n→Finset (Sym2 (vertexAt n))) (inc₀ : PWVertex→Finset PWEdge)
    (hi : ∀ n i f,f∈inc n i ↔ completeLow (c n ω) R f ∧
      ((completeConductanceNetwork (c n ω) (b n)).head f=i ∨
        (completeConductanceNetwork (c n ω) (b n)).tail f=i))
    (hi₀ : ∀ i f,f∈inc₀ i ↔ pwCost (gaps ω) f≤R ∧ (pwHead f=i ∨ pwTail f=i))
    (T : ∀ n,BoundedIncidence
      (physicalDegreeCut (completeConductanceNetwork (c n ω) (b n)) (completeLow (c n ω) R) (inc n) D))
    (T₀ : BoundedIncidence
      (physicalDegreeCut (pwNetwork (gaps ω) b₀ hs) (fun f => pwCost (gaps ω) f≤R) inc₀ D))
    (v : PWVertex) :
    (∀ᶠ n in atTop, ((T n).lift (e n)).nbr v = T₀.nbr v) ∧
    ∀ j, Tendsto (fun n => ((T n).lift (e n)).c v j) atTop (𝓝 (T₀.c v j)) := by
  classical
  obtain ⟨k,hRS,hk⟩ := actual_full_matching_chart c root gaps arr S r ω e h hSchedule R hFresh v
  have hrow : ∀ᶠ n in atTop, ((T n).lift (e n)).nbr v = T₀.nbr v := by
    obtain ⟨δ,hδ,_,hg,hm⟩ := hk 1 (by norm_num)
    filter_upwards [hm] with n ⟨hc,a,hea,p,hp,q,hq⟩
    rw [←hea]
    exact actual_bounded_row_match (c n ω) (b n) (gaps ω) b₀ hs (arr ω) (S k) R hRS
      (r k) D (root n ω) a (e n) (inc n) inc₀ (hi n) hi₀ (T n) T₀ p hp q hq δ hδ.le hc hg
  refine ⟨hrow,?_⟩
  intro j
  by_cases hj : j∈T₀.nbr v
  · let B := actualLimitPatch gaps arr S r k ω
    let L := B.cost v j
    have hz : j∈B.vertices := by
      obtain ⟨δ,hδ,_,hg,hm⟩ := hk 1 (by norm_num)
      obtain ⟨n,hc,a,hea,p,hp,q,hq⟩ := hm.exists
      have h : j∈T₀.nbr (e n a) := hea.symm ▸ hj
      obtain ⟨f,hf⟩ := (T₀.mem_nbr_iff _ _).mp h
      have ha : (pwCostGraph (gaps ω) (S k)).Adj (e n a) j :=
        ⟨f.val,f.property.1.trans hRS,hf⟩
      exact (actual_windowBall_iff _ (pwCostGraph_localfinite (gaps ω) (S k) (arr ω))
        _ _ _).mpr ⟨q.concat ha,by simp; omega⟩
    let fn (n : ℕ) : ℝ :=
      if h' : ∃ a z : vertexAt n,e n a=v ∧ e n z=j then
        c n ω s(h'.choose,h'.choose_spec.choose) else 0
    have hfn (n : ℕ) (a z : vertexAt n) (ha : e n a=v) (hz : e n z=j) :
        fn n = c n ω s(a,z) := by
      have h' : ∃ a z : vertexAt n,e n a=v ∧ e n z=j := ⟨a,z,ha,hz⟩
      simp only [fn, dif_pos h']
      exact congrArg (fun p : vertexAt n×vertexAt n => c n ω (Sym2.mk p))
        (Prod.ext ((e n).injective (h'.choose_spec.choose_spec.1.trans ha.symm))
          ((e n).injective (h'.choose_spec.choose_spec.2.trans hz.symm)))
    have hv (n : ℕ) (δ : ℝ)
        (hc : (actualFinitePatch c root S r n k ω).matches B (e n) δ)
        (a : vertexAt n) (hea : e n a=v)
        (p : (completeCutGraph (c n ω) (S k)).Walk (root n ω) a) (hp : p.length+2≤r k)
        (q : (pwCostGraph (gaps ω) (S k)).Walk [] (e n a)) (hq : q.length+2≤r k) :
        |fn n-L|≤δ := by
      obtain ⟨z,hzA,hez⟩ := (hc.1 _).mp hz
      have haA : a∈(actualFinitePatch c root S r n k ω).vertices :=
        mem_walkBall.mpr ⟨p,by omega⟩
      obtain ⟨f,hf⟩ := (T₀.mem_nbr_iff v j).mp hj
      have hadj : B.adjacent v j := ⟨f.val,f.property.1.trans hRS,hf⟩
      have hadd : B.adjacent (e n a) (e n z) := by rwa [hea,hez]
      have hadA := (hc.2 a haA z hzA).1.mpr hadd
      simpa [hfn n a z hea hez,L,hea,hez,actualFinitePatch,completeCostPatch] using
        (hc.2 a haA z hzA).2 hadA
    have hft : Tendsto fn atTop (𝓝 L) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨δ,hδ,hd,_,hm⟩ := hk (ε/2) (half_pos hε)
      filter_upwards [hm] with n ⟨hc,a,hea,p,hp,q,hq⟩
      rw [Real.dist_eq]
      exact ((hv n δ hc a hea p hp q hq).trans hd).trans_lt (half_lt_self hε)
    have heq : (fun n => Real.exp (-b n*fn n)) =ᶠ[atTop] fun n => ((T n).lift (e n)).c v j := by
      obtain ⟨δ,hδ,_,hg,hm⟩ := hk 1 (by norm_num)
      filter_upwards [hm,hrow] with n ⟨hc,a,hea,p,hp,q,hq⟩ hr
      obtain ⟨z,hzA,hez⟩ := (hc.1 _).mp hz
      have hj' : j∈((T n).lift (e n)).nbr v := hr.symm ▸ hj
      rw [←hea,←hez,lift_nbr_at] at hj'
      have hj'' : z∈(T n).nbr a := by simpa using hj'
      calc
        _ = Real.exp (-b n*c n ω s(a,z)) := by rw [hfn n a z hea hez]
        _ = (T n).c a z := (complete_bounded_row_weight _ _ _ _ _ _ _ _ hj'').symm
        _ = _ := by rw [←hea,←hez,lift_c_at]
    rw [pwit_bounded_row_weight (gaps ω) b₀ R hs (arr ω) D inc₀ T₀ (S k) (r k) [] v j hj]
    exact (Real.continuous_exp.continuousAt.tendsto.comp (hb.neg.mul hft)).congr' heq
  · have hzero : T₀.c v j=0 := T₀.asConductance.zeroOutside v j hj
    rw [hzero]
    apply tendsto_const_nhds.congr'
    filter_upwards [hrow] with n hr
    exact (((T n).lift (e n)).asConductance.zeroOutside v j (by change j∉((T n).lift (e n)).nbr v; rwa [hr])).symm

end MakWindow
