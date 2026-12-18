import SylvesterRecurrence

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle
set_option maxHeartbeats 1000000
variable {m : ℕ}
def partitionLeft (b : Fin m → Bool) := {j : Fin m // b j = true}
def partitionRight (b : Fin m → Bool) := {j : Fin m // b j ≠ true}

instance (b : Fin m → Bool) : Fintype (partitionLeft b) :=
  inferInstanceAs (Fintype {j : Fin m // b j = true})
instance (b : Fin m → Bool) : Fintype (partitionRight b) :=
  inferInstanceAs (Fintype {j : Fin m // b j ≠ true})

abbrev leftN (b : Fin m → Bool) := Fintype.card (partitionLeft b)
abbrev rightN (b : Fin m → Bool) := Fintype.card (partitionRight b)

def eleft (b : Fin m → Bool) := (Fintype.equivFin (partitionLeft b)).symm
def eright (b : Fin m → Bool) := (Fintype.equivFin (partitionRight b)).symm

def restLawEquiv (b : Fin m → Bool) : (Fin m → Plane) ≃ᵐ TwoLabels (leftN b) (rightN b) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => Plane) (fun j => b j = true)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (leftN b) => Plane)
      (Fintype.equivFin (partitionLeft b))).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (rightN b) => Plane)
      (Fintype.equivFin (partitionRight b))))

theorem restLawEquiv_apply_left (b : Fin m → Bool) (x : Fin m → Plane) (j : Fin (leftN b)) :
    (restLawEquiv b x).1 j = x (eleft b j).val := by
  let e := Fintype.equivFin (partitionLeft b)
  change MeasurableEquiv.piCongrLeft (fun _ => Plane) e
    (fun k : partitionLeft b => x k.val) j = _
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Plane) e
    (fun k : partitionLeft b => x k.val) (e.symm j)
theorem restLawEquiv_apply_right (b : Fin m → Bool) (x : Fin m → Plane) (j : Fin (rightN b)) :
    (restLawEquiv b x).2 j = x (eright b j).val := by
  let e := Fintype.equivFin (partitionRight b)
  change MeasurableEquiv.piCongrLeft (fun _ => Plane) e
    (fun k : partitionRight b => x k.val) j = _
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Plane) e
    (fun k : partitionRight b => x k.val) (e.symm j)

theorem restLawEquiv_preserves (K : Set Plane) (b : Fin m → Bool) :
    MeasurePreserving (restLawEquiv b) (massLaw m K) ((massLaw (leftN b) K).prod (massLaw (rightN b) K)) := by
  let μ := (volume : Measure Plane).restrict K
  exact ((measurePreserving_piCongrLeft (fun _ : Fin (leftN b) => μ)
      (Fintype.equivFin (partitionLeft b))).prod
    (measurePreserving_piCongrLeft (fun _ : Fin (rightN b) => μ)
      (Fintype.equivFin (partitionRight b)))).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ => μ) (fun j => b j = true))

def apexLawEquiv (i : Fin (m+1)) (b : Fin m → Bool) :
    (Fin (m+1) → Plane) ≃ᵐ Coupled (leftN b) (rightN b) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Plane) i).trans
    ((MeasurableEquiv.refl Plane).prodCongr (restLawEquiv b))

theorem apexLawEquiv_preserves (K : Set Plane) (i : Fin (m+1)) (b : Fin m → Bool) :
    MeasurePreserving (apexLawEquiv i b) (massLaw (m+1) K)
      (((volume : Measure Plane).restrict K).prod ((massLaw (leftN b) K).prod (massLaw (rightN b) K))) := by
  letI : SigmaFinite (massLaw m K) := by unfold massLaw; infer_instance
  letI : SigmaFinite (massLaw (leftN b) K) := by unfold massLaw; infer_instance
  letI : SigmaFinite (massLaw (rightN b) K) := by unfold massLaw; infer_instance
  exact ((MeasurePreserving.id _).prod (restLawEquiv_preserves K b)).comp
    (measurePreserving_piFinSuccAbove (fun _ => volume.restrict K) i)

theorem apexLawEquiv_apex (i : Fin (m+1)) (b : Fin m → Bool) (x : Fin (m+1) → Plane) :
    (apexLawEquiv i b x).1 = x i := rfl
theorem apexLawEquiv_left (i : Fin (m+1)) (b : Fin m → Bool) (x : Fin (m+1) → Plane)
    (j : Fin (leftN b)) : (apexLawEquiv i b x).2.1 j = x (i.succAbove (eleft b j).val) := by
  exact restLawEquiv_apply_left b _ j
theorem apexLawEquiv_right (i : Fin (m+1)) (b : Fin m → Bool) (x : Fin (m+1) → Plane)
    (j : Fin (rightN b)) : (apexLawEquiv i b x).2.2 j = x (i.succAbove (eright b j).val) := by
  exact restLawEquiv_apply_right b _ j

theorem apexAssignment_is_chosen {K : Set Plane} (hK : MeasurableSet K)
    (i : Fin (m+1)) (b : Fin m → Bool) :
    apexAssignment i b =ᵐ[massLaw (m+1) K]
      (apexLawEquiv i b) ⁻¹' chosenApexEvent (leftN b) (rightN b) K := by
  filter_upwards [massLaw_data_ae (m:=m+1) hK] with x hx
  apply propext
  change x ∈ apexAssignment i b ↔ apexLawEquiv i b x ∈ chosenApexEvent _ _ K
  let q := apexLawEquiv i b x
  let p := x i
  by_cases hp : 0 < p.2
  · have hqp : q.1 = p := rfl
    have hr : range x = insert p (range q.2.1 ∪ range q.2.2) := by
      ext y
      constructor
      · rintro ⟨j,rfl⟩
        by_cases hj : j=i
        · exact Or.inl (by simp [p,hj])
        · obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hj
          by_cases hb : b t = true
          · exact Or.inr (Or.inl ⟨(eleft b).symm ⟨t,hb⟩, by simp [q,apexLawEquiv_left,ht]⟩)
          · exact Or.inr (Or.inr ⟨(eright b).symm ⟨t,hb⟩, by simp [q,apexLawEquiv_right,ht]⟩)
      · rintro (rfl|(⟨j,rfl⟩|⟨j,rfl⟩))
        · exact ⟨i,rfl⟩
        · exact ⟨i.succAbove (eleft b j).val,by simp [q,apexLawEquiv_left]⟩
        · exact ⟨i.succAbove (eright b j).val,by simp [q,apexLawEquiv_right]⟩
    have he : p.1/p.2*p.2=p.1 := div_mul_cancel₀ _ hp.ne'
    have hpEq : (p.1/p.2*p.2,p.2)=p := Prod.ext he rfl
    have hhF :
        convexHull ℝ ({(0,0),(1,0)} ∪ range x) =
        convexHull ℝ ((range q.2.1 ∪ range q.2.2) ∪ {(0,0),(1,0),p}) := by
      rw [hr]
      congr 1
      ext y; simp only [mem_union,mem_insert_iff,mem_singleton_iff]; tauto
    have hsucc :
        x ∈ success (0,0) (1,0) ↔ insert p (range q.2.1 ∪ range q.2.2) ⊆
          frontier (convexHull ℝ ((range q.2.1 ∪ range q.2.2) ∪ {(0,0),(1,0),p})) := by
      simp only [success,mem_setOf_eq]
      rw [hhF,← hr]
      exact range_subset_iff.symm
    have heSec : q.2 ∈ Prod.mk p ⁻¹' chosenApexEvent (leftN b) (rightN b) K ↔
        q.2 ∈ fixedLabelEvent (leftN b) (rightN b) K (p.1/p.2) p.2 := by
      rw [chosenApexEvent_section _ _ K p hp]
    change x ∈ apexAssignment i b ↔ q ∈ chosenApexEvent _ _ K
    have hpPair : (p,q.2)=q := Prod.ext hqp.symm rfl
    rw [← hpPair]
    change x ∈ apexAssignment i b ↔ q.2 ∈ Prod.mk p ⁻¹' chosenApexEvent _ _ K
    rw [heSec]
    have hL (y : Plane) : y ∈ leftCap K (p.1/p.2) p.2 ↔
      y ∈ K ∧ 0 < y.2 ∧ y.2 < p.2 ∧ y.1*p.2 < p.1*y.2 := by
      change ((y ∈ K ∧ 0<y.2 ∧ y.2<p.2) ∧ y.1 < p.1/p.2*y.2) ↔ _
      rw [div_mul_eq_mul_div,lt_div_iff₀ hp]
      tauto
    have hR (y : Plane) : y ∈ rightCap K (p.1/p.2) p.2 ↔
      y ∈ K ∧ 0 < y.2 ∧ y.2 < p.2 ∧ p.2+(p.1-1)*y.2 < y.1*p.2 := by
      change ((y ∈ K ∧ 0<y.2 ∧ y.2<p.2) ∧ 1+(p.1/p.2-1/p.2)*y.2 < y.1) ↔ _
      have he : 1+(p.1/p.2-1/p.2)*y.2 = (p.2+(p.1-1)*y.2)/p.2 := by field_simp <;> ring
      rw [he,div_lt_iff₀ hp]
      tauto
    simp only [apexAssignment, mem_inter_iff, mem_setOf_eq, show (x i).2=p.2 by rfl,
      hp,true_and,mem_iInter,fixedLabelEvent,hpEq,hL,hR]
    constructor
    · rintro ⟨hs,hh⟩
      refine ⟨fun j => ?_,fun j => ?_,hsucc.mp hs⟩
      · have hz := hh (eleft b j).val
        have hB : b (eleft b j).val = true := (eleft b j).property
        rw [hB] at hz
        simpa only [q,apexLawEquiv_left, p,ite_true] using And.intro (hx _) hz
      · have hz := hh (eright b j).val
        have hB : b (eright b j).val ≠ true := (eright b j).property
        rw [if_neg hB] at hz
        simpa only [q,apexLawEquiv_right,p] using And.intro (hx _) hz
    · rintro ⟨h₁,h₂,hs⟩
      refine ⟨hsucc.mpr hs,fun j => ?_⟩
      by_cases hB : b j = true
      · have h := (h₁ ((eleft b).symm ⟨j,hB⟩)).2
        simpa only [q,apexLawEquiv_left, Equiv.apply_symm_apply,p,hB,ite_true] using h
      · have h := (h₂ ((eright b).symm ⟨j,hB⟩)).2
        simpa only [q,apexLawEquiv_right,Equiv.apply_symm_apply,p,if_neg hB] using h
  · have h : x ∉ apexAssignment i b := fun h => hp h.2.1
    have h' : apexLawEquiv i b x ∉ chosenApexEvent _ _ K := fun h => hp h.1
    simp [h,h']

theorem actual_assignment_integral {K : Set Plane} (hK : MeasurableSet K)
    (i : Fin (m+1)) (b : Fin m → Bool) :
    massLaw (m+1) K (apexAssignment i b) =
      ∫⁻ p : Plane, (if 0 < p.2 then
        massSuccess (leftN b) (leftCap K (p.1/p.2) p.2) (0,0) p *
        massSuccess (rightN b) (rightCap K (p.1/p.2) p.2) (1,0) p else 0) ∂(volume.restrict K) := by
  rw [measure_congr (apexAssignment_is_chosen hK i b)]
  have h := congrArg (fun (μ : Measure (Coupled (leftN b) (rightN b))) => μ (chosenApexEvent _ _ K))
    (apexLawEquiv_preserves K i b).map_eq
  change (Measure.map (apexLawEquiv i b) (massLaw (m+1) K)) (chosenApexEvent _ _ K) = _ at h
  rw [MeasurableEquiv.map_apply] at h
  rw [h]
  exact chosenApexEvent_mass _ _ K hK

end SylvesterTriangle
