import MakObservedLabel
open Filter Finset
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer

noncomputable def embeddedBond {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (ω : Ω)
    (e : ∀ n,finiteRelabel n) (b : ℕ→ℝ) (f : PWEdge) (n : ℕ) : L2 PWVertex :=
  orientedBond (pwHead f) (pwTail f)
    (Real.exp (-b n*embeddedPairCost c ω e (pwHead f) (pwTail f) n))

noncomputable def pwitOrientedBond (gaps : PWVertex→ℕ→ℝ) (b : ℝ) (f : PWEdge) : L2 PWVertex :=
  orientedBond (pwHead f) (pwTail f) (Real.exp (-b*pwCost gaps f))

theorem canonical_cutoff_bond_limit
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
    Tendsto (fun n => ⟪embeddedBond c ω e b f n, vertexResolvent (N n) ε (embeddedBond c ω e b j n)⟫_ℝ)
      atTop (𝓝 ⟪pwitOrientedBond (gaps ω) b₀ f, vertexResolvent N₀ ε
        (pwitOrientedBond (gaps ω) b₀ j)⟫_ℝ) := by
  letI : Nontrivial (L2 PWVertex) := by
    use vertexDelta [], 0
    intro hh
    have h := congrArg (fun x : L2 PWVertex => x []) hh
    simpa [vertexDelta,lp.single_apply,Pi.single_apply] using h
  let T (n : ℕ) := (canonicalFiniteCut (c n ω) (b n) R D (hB n) (hX n)).lift (e n)
  let T₀ := canonicalPWITCut (gaps ω) b₀ R D hs (arr ω) hB₀ hX₀
  let w (g : PWEdge) (n : ℕ) := Real.exp (-b n*embeddedPairCost c ω e (pwHead g) (pwTail g) n)
  let w₀ (g : PWEdge) := Real.exp (-b₀*pwCost (gaps ω) g)
  have hw (g : PWEdge) : Tendsto (w g) atTop (𝓝 (w₀ g)) :=
    exp_conductance_tendsto hb (actual_bond_label_convergence c root gaps arr S r ω e h hSchedule g).2
  have hR (g : PWEdge) (n : ℕ) : w g n≤1 := by
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hB n))
    unfold embeddedPairCost
    split_ifs
    · exact hX n _
    · exact le_rfl
  have hR₀ (g : PWEdge) : w₀ g≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB₀) (hX₀ g))
  dsimp only
  simp_rw [fun n => (T n).resolvent_graph_eq hε, T₀.resolvent_graph_eq hε]
  apply bounded_bilinear_resolvent_tendsto
    (fun n => (T n).asConductance) T₀.asConductance D (fun _ => rfl) rfl hε
    (embeddedBond c ω e b f) (embeddedBond c ω e b j)
    (pwitOrientedBond (gaps ω) b₀ f) (pwitOrientedBond (gaps ω) b₀ j) 4 (by norm_num)
  · intro n
    have h₁ := orientedBond_norm (pwHead f) (pwTail f) (w f n) (hR f n)
    have h₂ := orientedBond_norm (pwHead j) (pwTail j) (w j n) (hR j n)
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · have h₁ := orientedBond_norm (pwHead f) (pwTail f) (w₀ f) (hR₀ f)
    have h₂ := orientedBond_norm (pwHead j) (pwTail j) (w₀ j) (hR₀ j)
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · intro k
    have hPoint (v : PWVertex) := canonical_physical_powers c root gaps arr S r ω e h hSchedule R hFresh
      D b b₀ hb hs hB hX hB₀ hX₀ hε k v (embeddedBond c ω e b j) (pwitOrientedBond (gaps ω) b₀ j)
      (fun i => orientedBond_eval_tendsto (pwHead j) (pwTail j) (w j) (w₀ j) (hw j) i)
    simp only [embeddedBond,pwitOrientedBond,orientedBondPair]
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp (hw f)).mul
      ((hPoint (pwHead f)).sub (hPoint (pwTail f)))

end MakWindow
