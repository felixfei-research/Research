import CDBipPoly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace CDBipartite

private theorem commonly_small_exists_pos {P : ℝ→Prop} (h : ∀ᶠ x in 𝓝 0,P x) :
    ∃ x, 0<x ∧ P x := by
  obtain ⟨δ,hδ,hP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ/2,by linarith,hP ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
  linarith

private theorem commonly_small_exists_neg {P : ℝ→Prop} (h : ∀ᶠ x in 𝓝 0,P x) :
    ∃ x, x<0 ∧ P x := by
  obtain ⟨δ,hδ,hP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨-δ/2,by linarith,hP ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_neg (by linarith)]
  linarith

private theorem finite_nonzero_slope (P : Finset SlopePoly) (a b : ℝ) (hab : a<b)
    (h0 : ∀ p∈P,p≠0) : ∃ t∈Ioo a b, ∀ p∈P, (slopeA p).eval t≠0 := by
  classical
  let Bad := P.biUnion (fun p=>(slopeA p).roots.toFinset)
  obtain ⟨t,ht,hBad⟩ := (Set.Ioo_infinite hab).exists_notMem_finset Bad
  refine ⟨t,ht,?_⟩
  intro p hp h
  apply hBad
  exact Finset.mem_biUnion.mpr ⟨p,hp,by
    rw [Multiset.mem_toFinset, mem_roots (slopeA_ne_zero (h0 p hp))]
    exact h⟩

def Small (P : ℝ→ℝ→ℝ→Prop) :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ ε in 𝓝 (0:ℝ), ∀ᶠ η in 𝓝 (0:ℝ), P s ε η

private theorem Small.and {P Q : ℝ→ℝ→ℝ→Prop} (hP : Small P) (hQ : Small Q) :
    Small (fun s ε η=>P s ε η ∧ Q s ε η) := by
  unfold Small at *
  filter_upwards [hP,hQ] with s a b
  filter_upwards [a,b] with ε c d
  exact c.and d

private theorem Small.mono {P Q : ℝ→ℝ→ℝ→Prop} (hP : Small P)
    (h : ∀ s ε η, P s ε η → Q s ε η) : Small Q := by
  unfold Small at *
  exact hP.mono fun s hs => hs.mono fun ε he => he.mono fun η hh => h s ε η hh

private theorem Small.finite {I : Type*} (S : Finset I) (P : I→ℝ→ℝ→ℝ→Prop)
    (h : ∀ i∈S, Small (P i)) : Small (fun s ε η=>∀ i∈S,P i s ε η) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
      Filter.Eventually.of_forall fun _ => by simp
  | @insert i S hi ih =>
    have h₁ := h i (Finset.mem_insert_self ..)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact (h₁.and h₂).mono fun s ε η ⟨a,b⟩ => by simpa using And.intro a b

private theorem Small.samples_pos {P : ℝ→ℝ→ℝ→Prop} (h : Small P) :
    ∃ s ε η, 0<s ∧ 0<ε ∧ 0<η ∧ P s ε η := by
  obtain ⟨s,hs,hP⟩ := commonly_small_exists_pos h
  obtain ⟨ε,hε,hQ⟩ := commonly_small_exists_pos hP
  obtain ⟨η,hη,hR⟩ := commonly_small_exists_pos hQ
  exact ⟨s,ε,η,hs,hε,hη,hR⟩

private theorem Small.samples_neg {P : ℝ→ℝ→ℝ→Prop} (h : Small P) :
    ∃ s ε η, s<0 ∧ 0<ε ∧ 0<η ∧ P s ε η := by
  obtain ⟨s,hs,hP⟩ := commonly_small_exists_neg h
  obtain ⟨ε,hε,hQ⟩ := commonly_small_exists_pos hP
  obtain ⟨η,hη,hR⟩ := commonly_small_exists_pos hQ
  exact ⟨s,ε,η,hs,hε,hη,hR⟩

private theorem Small.leading (p : SlopePoly) (t : ℝ) (ht : (slopeA p).eval t ≠ 0) :
    Small (fun s ε η=>s≠0 → 0<ε → 0<η →
      0 < cdEval p t s ε η * (s^slopeParity p * (slopeA p).eval t)) := by
  unfold Small
  filter_upwards [cd_nested_sign p t ht] with s hs
  by_cases h0 : s=0
  · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ hn => (hn h0).elim
  filter_upwards [hs h0] with ε he
  by_cases hp : 0<ε
  · exact (he hp).mono fun η hη _ _ => hη
  · exact Filter.Eventually.of_forall fun _ _ hh => (hp hh).elim

theorem cd_lexicographic_obstruction (P : Finset SlopePoly)
    (hLeft : ∀ t∈Ioo (-1:ℝ) 0, Small (fun s ε η =>
      s≠0 → 0<ε → 0<η → ∀ p∈P, 0≤cdEval p t s ε η))
    (hRight : ∀ t∈Ioo (1:ℝ) 2, Small (fun s ε η =>
      0<s → 0<ε → 0<η → ∀ p∈P, 0≤cdEval p t s ε η))
    (hNot : ∀ t∈Ioo (1:ℝ) 2, Small (fun s ε η =>
      s<0 → 0<ε → 0<η → ¬∀ p∈P, 0≤cdEval p t s ε η)) :
    False := by
  classical
  let P' := P.filter (· ≠ 0)
  have h0 : ∀ p∈P',p≠0 := fun p h=>(Finset.mem_filter.mp h).2
  have hsub : ∀ p∈P',p∈P := fun p h=>(Finset.mem_filter.mp h).1
  obtain ⟨t0,ht0,hAt0⟩ := finite_nonzero_slope P' (-1) 0 (by norm_num) h0
  obtain ⟨t1,ht1,hAt1⟩ := finite_nonzero_slope P' 1 2 (by norm_num) h0
  have hL0 := Small.finite P' _ (fun p hp=>Small.leading p t0 (hAt0 p hp))
  have hL1 := Small.finite P' _ (fun p hp=>Small.leading p t1 (hAt1 p hp))
  have hLeft' := (hLeft t0 ht0).and hL0
  obtain ⟨s0,e0,y0,hs0,he0,hy0,hpre0,hpost0⟩ := hLeft'.samples_pos
  obtain ⟨s0',e0',y0',hs0',he0',hy0',hpre0',hpost0'⟩ := hLeft'.samples_neg
  have hA0 (p : SlopePoly) (hp : p∈P') : 0 < (slopeA p).eval t0 := by
    have h1 := hpost0 p hp hs0.ne' he0 hy0
    have h2 := hpre0 hs0.ne' he0 hy0 p (hsub p hp)
    have hp0 := pow_pos hs0 (slopeParity p)
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2) hp0.le
  have hEven (p : SlopePoly) (hp : p∈P') : Even (slopeParity p) := by
    have h1 := hpost0' p hp hs0'.ne he0' hy0'
    have h2 := hpre0' hs0'.ne he0' hy0' p (hsub p hp)
    have h3 := pos_of_mul_pos_left (pos_of_mul_pos_right h1 h2) (hA0 p hp).le
    rcases Nat.even_or_odd (slopeParity p) with h|h
    · exact h
    · exact False.elim ((not_lt_of_ge (h.pow_neg hs0').le) h3)
  obtain ⟨s1,e1,y1,hs1,he1,hy1,hpre1,hpost1⟩ := ((hRight t1 ht1).and hL1).samples_pos
  have hA1 (p : SlopePoly) (hp : p∈P') : 0 < (slopeA p).eval t1 := by
    have h1 := hpost1 p hp hs1.ne' he1 hy1
    have h2 := hpre1 hs1 he1 hy1 p (hsub p hp)
    have hp0 := pow_pos hs1 (slopeParity p)
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2) hp0.le
  obtain ⟨s2,e2,y2,hs2,he2,hy2,hpre2,hpost2⟩ := ((hNot t1 ht1).and hL1).samples_neg
  apply hpre2 hs2 he2 hy2
  intro p hp
  by_cases hp0 : p=0
  · simp [hp0,cdEval,subSlope,subSecond]
  have hp' : p∈P' := Finset.mem_filter.mpr ⟨hp,hp0⟩
  have h1 := hpost2 p hp' hs2.ne he2 hy2
  have h2 := mul_nonneg ((hEven p hp').pow_nonneg s2) (hA1 p hp').le
  exact (pos_of_mul_pos_left h1 h2).le

#print axioms cd_lexicographic_obstruction
end CDBipartite
