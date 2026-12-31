import CDMixedFiveSign
import Mathlib.Order.Interval.Set.Infinite

open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace CDBipartite

def MixedSmall (P : ℝ→ℝ→ℝ→ℝ→Prop) :=
  ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ e in 𝓝 (0:ℝ), ∀ᶠ y in 𝓝 (0:ℝ), ∀ᶠ z in 𝓝 (0:ℝ), P s e y z

theorem MixedSmall.and {P Q : ℝ→ℝ→ℝ→ℝ→Prop} (hP : MixedSmall P) (hQ : MixedSmall Q) :
    MixedSmall (fun s e y z => P s e y z ∧ Q s e y z) := by
  unfold MixedSmall at *
  filter_upwards [hP,hQ] with s a b
  filter_upwards [a,b] with e c d
  filter_upwards [c,d] with y f g
  exact f.and g

theorem MixedSmall.mono {P Q : ℝ→ℝ→ℝ→ℝ→Prop} (hP : MixedSmall P)
    (h : ∀ s e y z, P s e y z → Q s e y z) : MixedSmall Q := by
  unfold MixedSmall at *
  exact hP.mono fun s hs => hs.mono fun e he => he.mono fun y hy => hy.mono fun z hz => h _ _ _ _ hz

theorem MixedSmall.finite {I : Type*} (S : Finset I) (P : I→ℝ→ℝ→ℝ→ℝ→Prop)
    (h : ∀ i∈S, MixedSmall (P i)) : MixedSmall (fun s e y z => ∀ i∈S,P i s e y z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp
  | @insert i S hi ih =>
      have h1 := h i (Finset.mem_insert_self ..)
      have h2 := ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
      exact (h1.and h2).mono fun s e y z ⟨a,b⟩=>by simpa using And.intro a b

private theorem mixSmallPos {P : ℝ→Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∃ x, 0<x ∧ P x := by
  obtain ⟨d,hd,hP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d/2,by linarith,hP ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith

private theorem mixSmallNeg {P : ℝ→Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∃ x, x<0 ∧ P x := by
  obtain ⟨d,hd,hP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨-d/2,by linarith,hP ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_neg (by linarith)]; linarith

theorem MixedSmall.samples_pos {P : ℝ→ℝ→ℝ→ℝ→Prop} (h : MixedSmall P) :
    ∃ s e y z, 0<s ∧ 0<e ∧ 0<y ∧ 0<z ∧ P s e y z := by
  obtain ⟨s,hs,h1⟩ := mixSmallPos h
  obtain ⟨e,he,h2⟩ := mixSmallPos h1
  obtain ⟨y,hy,h3⟩ := mixSmallPos h2
  obtain ⟨z,hz,h4⟩ := mixSmallPos h3
  exact ⟨s,e,y,z,hs,he,hy,hz,h4⟩

theorem MixedSmall.samples_neg {P : ℝ→ℝ→ℝ→ℝ→Prop} (h : MixedSmall P) :
    ∃ s e y z, s<0 ∧ 0<e ∧ 0<y ∧ 0<z ∧ P s e y z := by
  obtain ⟨s,hs,h1⟩ := mixSmallNeg h
  obtain ⟨e,he,h2⟩ := mixSmallPos h1
  obtain ⟨y,hy,h3⟩ := mixSmallPos h2
  obtain ⟨z,hz,h4⟩ := mixSmallPos h3
  exact ⟨s,e,y,z,hs,he,hy,hz,h4⟩

theorem MixedSmall.leading (p : MixedSlopePoly) (t : ℝ) (ht : (mixLead p).eval t≠0) :
    MixedSmall (fun s e y z => s≠0 → 0<e → 0<y → 0<z →
      0 < mixEval t s e y z p * (s^mixParity p * (mixLead p).eval t)) := by
  unfold MixedSmall
  filter_upwards [mixed_five_sign p t ht] with s hs
  by_cases h0 : s=0
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ hn => (hn h0).elim
  filter_upwards [hs h0] with e he
  by_cases hp : 0<e
  · filter_upwards [he hp] with y hy
    by_cases hy0 : 0<y
    · exact (hy hy0).mono fun z hz _ _ _ => hz
    · exact Eventually.of_forall fun _ _ _ h => (hy0 h).elim
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h => (hp h).elim

theorem mixed_avoid_roots (P : Finset MixedSlopePoly)
    (h0 : ∀ p∈P,p≠0) (a b : ℝ) (hab : a<b) :
    ∃ t∈Ioo a b,∀ p∈P,(mixLead p).eval t≠0 := by
  classical
  let B := P.biUnion (fun p=>(mixLead p).roots.toFinset)
  obtain ⟨t,ht,hB⟩ := (Set.Ioo_infinite hab).exists_notMem_finset B
  refine ⟨t,ht,?_⟩
  intro p hp h
  apply hB
  exact Finset.mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr ((mem_roots (mixLead_ne (h0 p hp))).mpr h)⟩

theorem mixed_five_witness (P : Finset MixedSlopePoly) (h0 : ∀ p∈P,p≠0)
    (Q : ℝ→ℝ→ℝ→ℝ→ℝ→Prop)
    (hL : ∀ t∈Ioo (-1:ℝ) 0, MixedSmall (fun s e y z =>
      s≠0 → 0<e → 0<y → 0<z → ∀ p∈P,0≤mixEval t s e y z p))
    (hR : ∀ t∈Ioo (1:ℝ) 2, MixedSmall (fun s e y z =>
      0<s → 0<e → 0<y → 0<z → ∀ p∈P,0≤mixEval t s e y z p))
    (hQ : ∀ t∈Ioo (1:ℝ) 2, MixedSmall (fun s e y z =>
      s<0 → 0<e → 0<y → 0<z → Q t s e y z)) :
    ∃ t s e y z, t∈Ioo (1:ℝ) 2 ∧ s<0 ∧ 0<e ∧ 0<y ∧ 0<z ∧
       Q t s e y z ∧ ∀ p∈P,0<mixEval t s e y z p := by
  classical
  obtain ⟨t0,ht0,hAt0⟩ := mixed_avoid_roots P h0 (-1) 0 (by norm_num)
  obtain ⟨t1,ht1,hAt1⟩ := mixed_avoid_roots P h0 1 2 (by norm_num)
  have hL0 := MixedSmall.finite P _ (fun p hp=>MixedSmall.leading p t0 (hAt0 p hp))
  have hL1 := MixedSmall.finite P _ (fun p hp=>MixedSmall.leading p t1 (hAt1 p hp))
  have hLeft := (hL t0 ht0).and hL0
  obtain ⟨s0,e0,y0,z0,hs0,he0,hy0,hz0,hpre0,hpost0⟩ := hLeft.samples_pos
  obtain ⟨s0',e0',y0',z0',hs0',he0',hy0',hz0',hpre0',hpost0'⟩ := hLeft.samples_neg
  have hA0 (p : MixedSlopePoly) (hp : p∈P) : 0<(mixLead p).eval t0 := by
    have h1 := hpost0 p hp hs0.ne' he0 hy0 hz0
    have h2 := hpre0 hs0.ne' he0 hy0 hz0 p hp
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2) (pow_pos hs0 _).le
  have hEven (p : MixedSlopePoly) (hp : p∈P) : Even (mixParity p) := by
    have h1 := hpost0' p hp hs0'.ne he0' hy0' hz0'
    have h2 := hpre0' hs0'.ne he0' hy0' hz0' p hp
    have h3 := pos_of_mul_pos_left (pos_of_mul_pos_right h1 h2) (hA0 p hp).le
    rcases Nat.even_or_odd (mixParity p) with h|h
    · exact h
    · exact ((not_lt_of_ge (h.pow_neg hs0').le) h3).elim
  obtain ⟨s1,e1,y1,z1,hs1,he1,hy1,hz1,hpre1,hpost1⟩ := ((hR t1 ht1).and hL1).samples_pos
  have hA1 (p : MixedSlopePoly) (hp : p∈P) : 0<(mixLead p).eval t1 := by
    have h1 := hpost1 p hp hs1.ne' he1 hy1 hz1
    have h2 := hpre1 hs1 he1 hy1 hz1 p hp
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2) (pow_pos hs1 _).le
  obtain ⟨s2,e2,y2,z2,hs2,he2,hy2,hz2,hpre2,hpost2⟩ := ((hQ t1 ht1).and hL1).samples_neg
  refine ⟨t1,s2,e2,y2,z2,ht1,hs2,he2,hy2,hz2,hpre2 hs2 he2 hy2 hz2,?_⟩
  intro p hp
  have h1 := hpost2 p hp hs2.ne he2 hy2 hz2
  have h2 := mul_nonneg ((hEven p hp).pow_nonneg s2) (hA1 p hp).le
  exact pos_of_mul_pos_left h1 h2

#print axioms mixed_five_witness
end CDBipartite
