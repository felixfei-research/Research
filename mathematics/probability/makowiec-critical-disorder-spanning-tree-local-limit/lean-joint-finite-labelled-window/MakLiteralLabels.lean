import MakLabelledShape
open Filter MeasureTheory Set
open scoped Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exact_chart_shape
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n)
    (g : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (e : ∀ n,Ω→finiteRelabel n) (S : ℕ→ℝ) (r : ℕ→ℕ) (obs : ℕ)
    (ω : Ω) (hP : ∀ m,∀ᶠ n in atTop,originalUnmarkedPatch c o g arr S r n ω m (e n ω)) :
    ∀ᶠ n in atTop,chartBondPairs (actualFinitePatch c o S r n obs ω) (e n ω) =
      chartBondPairs (actualLimitPatch g arr S r obs ω) (Function.Embedding.refl _) := by
  filter_upwards [hP obs] with n hn
  exact chartBondPairs_exact_match _ _ _ _ (hn.2 obs le_rfl)

theorem exact_chart_labels
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n)
    (g : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (e : ∀ n,Ω→finiteRelabel n) (S : ℕ→ℝ) (r : ℕ→ℕ) (obs : ℕ)
    (ω : Ω) (hP : ∀ m,∀ᶠ n in atTop,originalUnmarkedPatch c o g arr S r n ω m (e n ω))
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (Q : BondShape)
    (hQ : chartBondPairs (actualLimitPatch g arr S r obs ω) (Function.Embedding.refl _) = Q) :
    Tendsto (fun n (i : FiberIndex Q) => embeddedPairCost c ω (fun j => e j ω) i.val.1 i.val.2 n)
      atTop (𝓝 (fun (i : FiberIndex Q) => pwCost (g ω) (realPWITBond i.val))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  let f := realPWITBond i.val
  have hp : i.val∈chartBondPairs (actualLimitPatch g arr S r obs ω) (Function.Embedding.refl _) :=
    hQ.symm ▸ i.property
  have hE : pwHead f=i.val.1 ∧ pwTail f=i.val.2 ∨ pwTail f=i.val.1 ∧ pwHead f=i.val.2 := by
    simpa only [f,pwitFiberEdge_eq_real] using (pwit_real_slot (g ω) (arr ω) (S obs) (r obs) i.val hp).2
  have ht := (actual_bond_label_convergence c o g arr S r ω (fun n => e n ω) hP hSchedule f).2
  rcases hE with ⟨hh,ht'⟩|⟨ht',hh⟩
  · simpa only [hh,ht'] using ht
  · apply ht.congr'
    exact Eventually.of_forall fun n => by rw [hh,ht']; exact embedded_pair_cost_swap c ω (fun j => e j ω) i.val.2 i.val.1 n
end MakWindow
