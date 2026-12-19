import MakCanonicalInc
open Filter Finset
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer

noncomputable def canonicalFiniteCut {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V→ℝ) (b R : ℝ) (D : ℕ) (hB : 0≤b) (hX : ∀ e,0≤x e) :
    BoundedIncidence (physicalDegreeCut (completeConductanceNetwork x b)
      (completeLow x R) (completeInc x b R) D) :=
  physicalDegreeBound _ _ _ D (complete_inc_mem x b R) (fun e _ => Real.exp_le_one_iff.mpr
    (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hB (hX e))))

noncomputable def canonicalPWITCut (g : PWVertex→ℕ→ℝ) (b R : ℝ) (D : ℕ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost g (v,k))))
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop)
    (hB : 0≤b) (hX : ∀ e,0≤pwCost g e) :
    BoundedIncidence (physicalDegreeCut (pwNetwork g b hs)
      (fun f => pwCost g f≤R) (pwitInc g b R hs arr) D) :=
  physicalDegreeBound _ _ _ D (pwit_inc_mem g b R hs arr) (fun e _ => Real.exp_le_one_iff.mpr
    (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hB (hX e))))

theorem canonical_physical_powers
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
    {ε : ℝ} (hε : 0<ε) (j : ℕ) (v : PWVertex)
    (f : ℕ→L2 PWVertex) (f₀ : L2 PWVertex)
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (f₀ i))) :
    let T (n : ℕ) := (canonicalFiniteCut (c n ω) (b n) R D (hB n) (hX n)).lift (e n)
    let T₀ := canonicalPWITCut (gaps ω) b₀ R D hs (arr ω) hB₀ hX₀
    Tendsto (fun n => (((((T n).asConductance.step hε).operator)^j) (f n)) v)
      atTop (𝓝 (((T₀.asConductance.step hε).operator^j) f₀ v)) := by
  dsimp only
  let T (n : ℕ) := canonicalFiniteCut (c n ω) (b n) R D (hB n) (hX n)
  let T₀ := canonicalPWITCut (gaps ω) b₀ R D hs (arr ω) hB₀ hX₀
  have hrows i := actual_retained_rows_tendsto c root gaps arr S r ω e h hSchedule R hFresh
    D b b₀ hb hs (fun n => completeInc (c n ω) (b n) R) (pwitInc (gaps ω) b₀ R hs (arr ω))
    (fun n => complete_inc_mem (c n ω) (b n) R) (pwit_inc_mem (gaps ω) b₀ R hs (arr ω)) T T₀ i
  apply exact_row_to_all_local_powers
    (fun n => ((T n).lift (e n)).asConductance) T₀.asConductance D (fun _ => rfl) rfl
    (pwCostGraph (gaps ω) R) ?_ (fun i => (hrows i).1) (fun i => (hrows i).2) hε j v f f₀ hf
  intro i z hz
  obtain ⟨q,hq⟩ := (T₀.mem_nbr_iff i z).mp hz
  exact Or.inr ⟨q.val,q.property.1,hq⟩

end MakWindow
