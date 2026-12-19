import MakExactChartCut
open Finset Filter
open scoped Topology
namespace MakWindow

theorem pwit_root_reachable_at_finite_cut (gaps : PWVertex→ℕ→ℝ) (v : PWVertex) :
    ∃ S : ℝ, ∀ R≥S, ∃ p : (pwCostGraph gaps R).Walk [] v,p.length=v.length := by
  induction v with
  | nil => exact ⟨0,fun _ _ => ⟨.nil,rfl⟩⟩
  | cons k v ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨max S (pwCost gaps (v,k)),?_⟩
    intro R hR
    obtain ⟨p,hp⟩ := hS R ((le_max_left _ _).trans hR)
    have he : (pwCostGraph gaps R).Adj v (k::v) :=
      ⟨(v,k),(le_max_right _ _).trans hR,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨p.concat he,by simpa using congrArg Nat.succ hp⟩

theorem eventual_chart_match_arbitrary_precision
    {Ω : Type*} (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (root : ∀ n, Ω→vertexAt n)
    (gaps : Ω→PWVertex→ℕ→ℝ)
    (arr : ∀ ω v,Filter.Tendsto (fun k => pwCost (gaps ω) (v,k)) Filter.atTop Filter.atTop)
    (S : ℕ→ℝ) (r : ℕ→ℕ) (ω : Ω) (e : ∀ n,finiteRelabel n)
    (h : ∀ m, ∀ᶠ n in Filter.atTop, originalUnmarkedPatch c root gaps arr S r n ω m (e n))
    (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in Filter.atTop, (actualFinitePatch c root S r n k ω).matches
       (actualLimitPatch gaps arr S r k ω) (e n) δ ∧ e n (root n ω)=[] := by
  obtain ⟨m,hm⟩ := exists_nat_gt δ⁻¹
  have hM : (m:ℝ) < ((max m k:ℕ):ℝ)+1 := by
    have hmle : (m:ℝ)≤((max m k:ℕ):ℝ) := Nat.cast_le.mpr (le_max_left m k)
    linarith
  have hh : (1:ℝ)/(((max m k:ℕ):ℝ)+1) ≤ δ := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<((max m k:ℕ):ℝ)+1)]
    have hd : δ⁻¹ < ((max m k:ℕ):ℝ)+1 := hm.trans hM
    have hd' : δ⁻¹*δ < (((max m k:ℕ):ℝ)+1)*δ := mul_lt_mul_of_pos_right hd hδ
    rw [inv_mul_cancel₀ hδ.ne',mul_comm] at hd'
    exact hd'.le
  filter_upwards [h (max m k)] with n hn
  exact ⟨CostPatch.matches_mono _ _ _ hh (hn.2 k (le_max_right _ _)),hn.1⟩

end MakWindow

namespace MakWindow
theorem uniform_finite_chart_gap {V : Type*} [DecidableEq V]
    (B : CostPatch V) (R : ℝ)
    (hFresh : ∀ x∈B.vertices, ∀ y∈B.vertices, B.adjacent x y → B.cost x y≠R) :
    ∃ δ > (0:ℝ), ∀ x∈B.vertices,∀ y∈B.vertices,
      B.adjacent x y → δ < |B.cost x y-R| := by
  classical
  let Q := (B.vertices.product B.vertices).filter (fun p => B.adjacent p.1 p.2)
  let f := fun p : V×V => |B.cost p.1 p.2-R|
  by_cases hQ : Q.Nonempty
  · obtain ⟨p,hp,hmin⟩ := exists_min_image Q f hQ
    have hs := mem_filter.mp hp
    have ht := mem_product.mp hs.1
    have hp' : 0<f p := abs_pos.mpr (sub_ne_zero.mpr (hFresh _ ht.1 _ ht.2 hs.2))
    exact ⟨f p/2,by positivity,fun x hx y hy hxy =>
      (half_lt_self hp').trans_le (hmin (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩))⟩
  · exact ⟨1,by norm_num,fun x hx y hy hxy =>
      (hQ ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩).elim⟩
end MakWindow
