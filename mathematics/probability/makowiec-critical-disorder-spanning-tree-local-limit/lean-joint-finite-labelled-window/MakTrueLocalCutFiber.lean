import MakTruePWITCutFiber
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_fiber_cut_limit
    (μ : Measure Ω) (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n)
    (g : Ω→PWVertex→ℕ→ℝ) (b : ℕ→ℝ) (b₀ : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (hb : Tendsto b atTop (𝓝 b₀)) (hB : ∀ n,0≤b n) (hX : ∀ n ω f,0≤c n ω f)
    (hB₀ : 0≤b₀) (hX₀ : ∀ ω f,0≤pwCost (g ω) f)
    (hc : ∀ n f,Measurable (fun ω => c n ω f)) (ho : ∀ n i,MeasurableSet {ω | o n ω=i})
    (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (e : ∀ n,Ω→finiteRelabel n) (he : ∀ n,Measurable (e n))
    (S : ℕ→ℝ) (r : ℕ→ℕ) (obs : ℕ) (Rmin : ℕ) (hObs : S obs≤Rmin) (Q : BondShape)
    (ω : Ω) (h : ∀ m, ∀ᶠ n in atTop,originalUnmarkedPatch c o g arr S r n ω m (e n ω))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (R D : ℕ) (hFresh : ∀ f,pwCost (g ω) f≠R)
    {ε : ℝ} (hε : 0<ε) :
    let F n := finitePhysicalFiber μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
      (e n) (he n) (S obs) (r obs) Rmin hObs Q
    let G := pwitPhysicalFiber μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q
    Tendsto (fun n => (F n).cut ε R D ω) atTop (𝓝 (G.cut ε R D ω)) := by
  classical
  let F n := finitePhysicalFiber μ n (c n) (o n) (b n) (hB n) (hX n) (hc n) (ho n)
      (e n) (he n) (S obs) (r obs) Rmin hObs Q
  let G := pwitPhysicalFiber μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q
  let A n := actualFinitePatch c o S r n obs ω
  let B := actualLimitPatch g arr S r obs ω
  let J := chartBondPairs B (Function.Embedding.refl _)
  have hShape : ∀ᶠ n in atTop,chartBondPairs (A n) (e n ω)=J := by
    filter_upwards [h obs] with n hn
    exact chartBondPairs_exact_match (A n) B (e n ω) _ (hn.2 obs le_rfl)
  change Tendsto (fun n => (F n).cut ε R D ω) atTop (𝓝 (G.cut ε R D ω))
  by_cases hA : ω∈G.active
  · have hJ : J=Q := hA
    have hA' : ∀ᶠ n in atTop,ω∈(F n).active := hShape.mono fun n hn => hn.trans hJ
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let f := realPWITBond i.val
    let f' := realPWITBond j.val
    have hp (k : FiberIndex Q) : k.val∈chartBondPairs B (Function.Embedding.refl _) :=
      hJ.symm ▸ k.property
    have hP (k : FiberIndex Q) : pwHead (realPWITBond k.val)=k.val.1 ∧ pwTail (realPWITBond k.val)=k.val.2 ∨
        pwTail (realPWITBond k.val)=k.val.1 ∧ pwHead (realPWITBond k.val)=k.val.2 := by
      simpa only [pwitFiberEdge_eq_real] using
        (pwit_real_slot (g ω) (arr ω) (S obs) (r obs) k.val (hp k)).2
    have hn (k : FiberIndex Q) : k.val.1≠k.val.2 := by
      obtain ⟨_,_,_,_,_,_,_,h⟩ := (chartBondPairs_mem _ _ _).mp (hp k)
      exact fun he => (lt_irrefl _ (he ▸ h)).elim
    have hv := canonical_cutoff_fiber_entries c o g arr S r ω (fun n => e n ω) h hSchedule R hFresh
      D b b₀ hb (hs ω) hB (fun n => hX n ω) hB₀ (hX₀ ω) hε f f'
    have ht : Tendsto (fun _ : ℕ => alignSign (pwHead f) i.val.1) atTop
      (𝓝 (alignSign (pwHead f) i.val.1)) := tendsto_const_nhds
    have hv' := (ht.mul hv).mul_const (alignSign (pwHead f') j.val.1)
    rw [true_pwit_fiber_cut_entry μ g b₀ arr hs hB₀ hX₀ hg (S obs) (r obs) Rmin hObs Q ω R D hε i j hA] 
    apply hv'.congr'
    filter_upwards [hA'] with n hn'
    rw [true_finite_fiber_cut_entry μ c o b hB hX hc ho e he (S obs) (r obs) Rmin hObs Q ω n R D hε i j hn']
    simp only [embedded_bond_align c ω (fun n => e n ω) b f i.val n (hn i) (hP i),
      embedded_bond_align c ω (fun n => e n ω) b f' j.val n (hn j) (hP j),
      pwit_slot_nbr_align _ i.val f (hP i),pwit_slot_nbr_align _ j.val f' (hP j),
      resolvent_smul,real_inner_smul_left,real_inner_smul_right]
    split_ifs <;> ring
  · have hJ : J≠Q := hA
    have hA' : ∀ᶠ n in atTop,ω∉(F n).active := hShape.mono fun n hh hf => hJ (hh.symm.trans hf)
    have hg : G.cut ε R D ω = (fun _ _ => 0) := by funext i j; exact if_neg hA
    rw [hg]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA'] with n hn
    funext i j
    exact (if_neg hn).symm

end MakWindow
