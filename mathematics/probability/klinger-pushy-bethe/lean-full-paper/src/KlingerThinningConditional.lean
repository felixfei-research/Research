import KlingerThinningProduct

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

def thinningEvent (D : ℕ) (ω : Address→Bool) : Set (Address→Bool) :=
  {η | treeSurvives D (markField (ω,η))}

def thinningMass (D : ℕ) (q : ℝ≥0) (hq : q≤1) (ω : Address→Bool) : ℝ≥0∞ :=
  siteVacancyLaw Address q hq (thinningEvent D ω)

theorem markField_measurable : Measurable markField := by unfold markField; fun_prop

theorem thinningEvent_measurable (D : ℕ) (ω : Address→Bool) : MeasurableSet (thinningEvent D ω) :=
  (treeSurvives_measurable D).preimage (markField_measurable.comp (measurable_const.prodMk measurable_id))

theorem thinningMass_measurable (D : ℕ) (q : ℝ≥0) (hq : q≤1) :
    Measurable (thinningMass D q hq) := by
  let E := markField ⁻¹' {ω | treeSurvives D ω}
  exact measurable_measure_prodMk_left ((treeSurvives_measurable D).preimage markField_measurable)

theorem childField_law (i : ℕ) (q : ℝ≥0) (hq : q≤1) :
    (siteVacancyLaw Address q hq).map (fun ω=>childField ω i)=siteVacancyLaw Address q hq :=
  siteLaw_restrict_injection (fun a=>i::a) (by intro a b he; simpa using he) q hq

theorem root_one_child_probability (D : ℕ) (q : ℝ≥0) (hq : q≤1) (i : Fin D) (E : Set (Address→Bool))
    (hE : MeasurableSet E) :
    siteVacancyLaw Address q hq {η | η []=true ∧ childField η i.val∈E} =
      (q:ℝ≥0∞)*siteVacancyLaw Address q hq E := by
  classical
  let U : Option (Fin D)→Set (Address→Bool) := fun j=>match j with
    | none => {η | η []=true}
    | some j => if j=i then E else Set.univ
  let F (ω : Address→Bool) (j : Option (Fin D)) (a : Address) := ω (rootChildCoord D (j,a))
  have hU (j : Option (Fin D)) : MeasurableSet (U j) := by
    cases j
    · exact (measurableSet_singleton true).preimage (measurable_pi_apply [])
    · simp only [U]; split_ifs
      · exact hE
      · exact MeasurableSet.univ
  have he : {η : Address→Bool | η []=true ∧ childField η i.val∈E} = F ⁻¹' Set.univ.pi U := by
    ext ω
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_setOf_eq]
    constructor
    · rintro ⟨h,h'⟩ (_|j)
      · exact h
      · by_cases hj:j=i
        · subst j; simpa [U,F,rootChildCoord,childField] using h'
        · simp [U,hj]
    · intro h
      refine ⟨h none,?_⟩
      simpa [U,F,rootChildCoord,childField] using h (some i)
  rw [he,←Measure.map_apply (by unfold F; fun_prop) (.univ_pi hU),root_children_law,
    Measure.pi_pi,Fintype.prod_option]
  simp only [U,fieldRoot_probability,if_true]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hn; simp [hn]
  · simp

theorem thinning_positive_rec (D : ℕ) (q : ℝ≥0) (hq : q≤1) (hq0 : 0<q)
    (ω : Address→Bool) :
    0<thinningMass D q hq ω ↔ ω []=true ∧ ∃ i : Fin D,0<thinningMass D q hq (childField ω i.val) := by
  constructor
  · intro h
    by_contra! hn
    by_cases hω:ω []=true
    · have hn := hn hω
      let E (i : Fin D) := (fun η=>childField η i.val) ⁻¹' thinningEvent D (childField ω i.val)
      have hs : thinningEvent D ω⊆⋃ i,E i := by
        intro η hη
        obtain ⟨_,i,hi⟩ := (treeSurvives_rec D _).mp hη
        exact Set.mem_iUnion.mpr ⟨i,hi⟩
      have hE (i : Fin D) : siteVacancyLaw Address q hq (E i)=0 := by
        unfold E
        rw [←Measure.map_apply (by unfold childField; fun_prop) (thinningEvent_measurable _ _),childField_law]
        exact nonpos_iff_eq_zero.mp (hn i)
      have hz := (measure_mono (μ:=siteVacancyLaw Address q hq) hs).trans (measure_iUnion_le E)
      rw [show (∑' i,siteVacancyLaw Address q hq (E i))=0 by simp [hE]] at hz
      exact (not_le_of_gt h) hz
    · have he : thinningEvent D ω=∅ := by
        ext η
        have he : ¬treeSurvives D (markField (ω,η)) := fun ht=>hω (by have hh := ht 0; change (ω [] && η [])=true at hh; exact (Bool.and_eq_true_iff.mp hh).1)
        simp [thinningEvent,he]
      simp [thinningMass,he] at h
  · rintro ⟨h,i,hi⟩
    let E := thinningEvent D (childField ω i.val)
    have hs : {η : Address→Bool | η []=true ∧ childField η i.val∈E}⊆thinningEvent D ω := by
      rintro η ⟨hη,hE⟩
      apply (treeSurvives_rec D _).mpr
      exact ⟨by simp [markField,h,hη],i,hE⟩
    have hμ := measure_mono (μ:=siteVacancyLaw Address q hq) hs
    rw [root_one_child_probability D q hq i E (thinningEvent_measurable _ _)] at hμ
    exact lt_of_lt_of_le (ENNReal.mul_pos (by exact_mod_cast hq0.ne') hi.ne') hμ

#print axioms thinningMass_measurable
#print axioms thinning_positive_rec
end PushyBethe
