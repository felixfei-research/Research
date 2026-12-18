import SylvesterGenericSample
import SylvesterCapArea

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle
set_option maxHeartbeats 1000000

def apexAssignment {m : ℕ} (i : Fin (m+1)) (b : Fin m → Bool) :
    Set (Fin (m+1) → Plane) :=
    success (0,0) (1,0) ∩
      ({x | 0 < (x i).2} ∩ ⋂ j, {x | let p := x i; let q := x (i.succAbove j);
        0 < q.2 ∧ q.2 < p.2 ∧
          if b j then q.1*p.2 < p.1*q.2 else p.2+(p.1-1)*q.2 < q.1*p.2})

theorem assignment_measurable {m : ℕ} (i : Fin (m+1)) (b : Fin m → Bool) :
    MeasurableSet (apexAssignment i b) := by
  refine (success_measurable _ _).inter ((isOpen_lt continuous_const (continuous_apply i).snd).measurableSet.inter
    (MeasurableSet.iInter fun j => ?_))
  let p (x : Fin (m+1) → Plane) := x i
  let q (x : Fin (m+1) → Plane) := x (i.succAbove j)
  have hp : Continuous p := continuous_apply i
  have hq : Continuous q := continuous_apply (i.succAbove j)
  change MeasurableSet {x | 0 < (q x).2 ∧ (q x).2 < (p x).2 ∧
    if b j then (q x).1*(p x).2 < (p x).1*(q x).2 else
      (p x).2+((p x).1-1)*(q x).2 < (q x).1*(p x).2}
  cases hb : b j
  · simp only [Bool.false_eq_true, if_false]
    exact (isOpen_lt continuous_const hq.snd).measurableSet.inter
      ((isOpen_lt hq.snd hp.snd).measurableSet.inter
        (isOpen_lt (hp.snd.add ((hp.fst.sub continuous_const).mul hq.snd))
          (hq.fst.mul hp.snd)).measurableSet)
  · simp only [if_true]
    exact (isOpen_lt continuous_const hq.snd).measurableSet.inter
      ((isOpen_lt hq.snd hp.snd).measurableSet.inter
        (isOpen_lt (hq.fst.mul hp.snd) (hp.fst.mul hq.snd)).measurableSet)

theorem assignment_disjoint {m : ℕ} :
    Pairwise (fun i j : Fin (m+1) × (Fin m → Bool) =>
      Disjoint (apexAssignment i.1 i.2) (apexAssignment j.1 j.2)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have done (k : Fin (m+1) × (Fin m → Bool))
      (hk : x ∈ apexAssignment k.1 k.2) (n : Fin m) :
      let p := x k.1; let q := x (k.1.succAbove n)
      0 < q.2 ∧ q.2 < p.2 ∧
        if k.2 n then q.1*p.2 < p.1*q.2 else p.2+(p.1-1)*q.2 < q.1*p.2 :=
    mem_iInter.mp hk.2.2 n
  by_cases he : i.1=j.1
  · have hL : i.2 ≠ j.2 := fun hh => hij (Prod.ext he hh)
    obtain ⟨n,hn⟩ := Function.ne_iff.mp hL
    have h₁ := (done i hx n)
    have h₂ := (done j hx' n)
    simp only [← he] at h₂
    cases hA : i.2 n <;> cases hB : j.2 n <;> simp_all <;> linarith
  · have hi : j.1 ≠ i.1 := fun h => he h.symm
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq he
    have h₁ := (done i hx a).2.1
    have h₂ := (done j hx' b).2.1
    rw [ha] at h₁
    rw [hb] at h₂
    linarith

theorem successful_assignment_partition (K : NormalBody) (m : ℕ) :
    success (m:=m+1) (0,0) (1,0) =ᵐ[massLaw (m+1) K.carrier]
      ⋃ ib : Fin (m+1) × (Fin m → Bool), apexAssignment ib.1 ib.2 := by
  have hP : ∀ᵐ x ∂massLaw (m+1) K.carrier, ∀ n, 0 < (x n).2 := by
    have hn : ∀ᵐ x ∂massLaw (m+1) K.carrier, ∀ n, (x n).2 ≠ 0 :=
      ae_all_iff.mpr (fun n => ae_iff.mpr (by
        simpa using massLaw_eval_null (K:=K.carrier) n
          ((isClosed_eq continuous_snd continuous_const).measurableSet :
            MeasurableSet {q : Plane | q.2=0}) (sameHeight_null (0,0))))
    filter_upwards [hn,massLaw_data_ae (m:=m+1) K.compact.isClosed.measurableSet] with x h₁ h₂ n
    exact lt_of_le_of_ne (K.heightBounds (h₂ n)).1 (h₁ n).symm
  have hGeneric : ∀ᵐ x ∂massLaw (m+1) K.carrier, ∀ i : Fin (m+1), ∀ j : Fin m,
      (x (i.succAbove j)).2 ≠ (x i).2 ∧
      (x (i.succAbove j)).1 * (x i).2 ≠ (x i).1*(x (i.succAbove j)).2 ∧
      (x (i.succAbove j)).1 * (x i).2 ≠ (x i).2+((x i).1-1)*(x (i.succAbove j)).2 := by
    have h := ae_all_iff.mpr (fun i : Fin (m+1) => ae_all_iff.mpr
      (fun j : Fin m => apexes_avoid_two_lines (K:=K.carrier) i j))
    filter_upwards [hP,h] with x hp h i j
    exact (h i j).resolve_right (not_le.mpr (hp i))
  filter_upwards [hP,hGeneric] with x hx hg
  apply propext
  change x ∈ success (0,0) (1,0) ↔ x ∈ ⋃ ib : Fin (m+1) × (Fin m → Bool), apexAssignment ib.1 ib.2
  simp only [mem_iUnion]
  constructor
  · intro hSuccess
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m+1)))
      (fun n => (x n).2) Finset.univ_nonempty
    let p := x i
    let a := p.1/p.2
    have hp : 0 < p.2 := hx i
    have he : a*p.2=p.1 := div_mul_cancel₀ _ hp.ne'
    have hpEq : (a*p.2,p.2)=p := Prod.ext he rfl
    let S := range (fun j : Fin m => x (i.succAbove j))
    have hxRange : range x = insert p S := by
      ext y
      constructor
      · rintro ⟨k,rfl⟩
        by_cases hk : k=i
        · exact Or.inl (by simp [p,hk])
        · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hk
          exact Or.inr ⟨j, congrArg x hj⟩
      · rintro (rfl|⟨j,rfl⟩)
        · exact ⟨i,rfl⟩
        · exact ⟨i.succAbove j,rfl⟩
    have hHull :
      convexHull ℝ ({(0,0),(1,0)} ∪ range x) =
        convexHull ℝ (S ∪ {(0,0),(1,0),(a*p.2,p.2)}) := by
      rw [hxRange,hpEq]
      congr 1
      ext y
      simp only [mem_union,mem_insert_iff,mem_singleton_iff]
      tauto
    have noMid : Disjoint S (openMiddle a p.2) := by
      apply triangle_interior_blocks a p.2 hp
      rintro _ ⟨j,rfl⟩
      exact hHull ▸ hSuccess (i.succAbove j)
    let b (j : Fin m) : Bool := decide ((x (i.succAbove j)).1*p.2 < p.1*(x (i.succAbove j)).2)
    refine ⟨(i,b), hSuccess, hp, mem_iInter.mpr (fun j => ?_)⟩
    let q := x (i.succAbove j)
    have hlt : q.2 < p.2 := lt_of_le_of_ne (hi _ (Finset.mem_univ _)) (hg i j).1
    refine ⟨hx _,hlt,?_⟩
    by_cases hl : q.1*p.2 < p.1*q.2
    · change (if b j then q.1*p.2 < p.1*q.2 else p.2+(p.1-1)*q.2 < q.1*p.2)
      have hb : b j = true := decide_eq_true hl
      simpa only [hb,ite_true] using hl
    · have hl' : a*q.2 < q.1 := by
        dsimp [a]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
        exact lt_of_le_of_ne (le_of_not_gt hl) (hg i j).2.1.symm
      have hqMid : q ∉ openMiddle a p.2 := Set.disjoint_left.mp noMid ⟨j,rfl⟩
      have hr : 1+(a-1/p.2)*q.2 ≤ q.1 := by
        by_contra! hr
        exact hqMid ⟨hx _,hlt,hl',hr⟩
      have hrE : 1+(a-1/p.2)*q.2 = (p.2+(p.1-1)*q.2)/p.2 := by dsimp [a]; field_simp <;> ring
      rw [hrE, div_le_iff₀ hp] at hr
      have hr' := lt_of_le_of_ne hr (hg i j).2.2.symm
      change (if b j then q.1*p.2 < p.1*q.2 else p.2+(p.1-1)*q.2 < q.1*p.2)
      have hb : b j = false := decide_eq_false hl
      simpa only [hb, Bool.false_eq_true, if_false] using hr'
  · rintro ⟨ib,h⟩
    exact h.1

theorem actual_probability_is_sum (K : NormalBody) (m : ℕ) :
    massSuccess (m+1) K.carrier (0,0) (1,0) =
      ∑ ib : Fin (m+1) × (Fin m → Bool), massLaw (m+1) K.carrier (apexAssignment ib.1 ib.2) := by
  unfold massSuccess
  rw [measure_congr (successful_assignment_partition K m),
    measure_iUnion assignment_disjoint (fun ib => assignment_measurable ib.1 ib.2), tsum_fintype]

end SylvesterTriangle
