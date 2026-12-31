import KlingerAbstractTree

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

theorem fieldRoot_probability (p : ℝ≥0) (hp : p≤1) (t : Bool) :
    siteVacancyLaw Address p hp {ω | ω []=t} =
      if t=true then (p:ℝ≥0∞) else ((1-p:ℝ≥0):ℝ≥0∞) := by
  change siteVacancyLaw Address p hp ((fun ω=>ω []) ⁻¹' {t})=_
  rw [←Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton t)]
  unfold siteVacancyLaw
  rw [(measurePreserving_eval_infinitePi (fun _ : Address=>vacancyBernoulli p hp) []).map_eq,
    vacancy_bernoulli_singleton]

theorem root_and_all_probability (D : ℕ) (p : ℝ≥0) (hp : p≤1) (E : Set (Address→Bool))
    (hE : MeasurableSet E) :
    siteVacancyLaw Address p hp {ω | ω []=true ∧ ∀ i : Fin D,childField ω i.val∈E} =
      (p:ℝ≥0∞)*(siteVacancyLaw Address p hp E)^D := by
  classical
  let U : Option (Fin D)→Set (Address→Bool) := fun i=>match i with
    | none => {ω | ω []=true}
    | some _ => E
  let F (ω : Address→Bool) (i : Option (Fin D)) (a : Address) := ω (rootChildCoord D (i,a))
  have hU (i : Option (Fin D)) : MeasurableSet (U i) := by
    cases i
    · exact (measurableSet_singleton true).preimage (measurable_pi_apply [])
    · exact hE
  have he : {ω : Address→Bool | ω []=true ∧ ∀ i : Fin D,childField ω i.val∈E} = F ⁻¹' Set.univ.pi U := by
    ext ω
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_setOf_eq]
    constructor
    · rintro ⟨h,h'⟩ (_|i)
      · exact h
      · exact h' i
    · intro h
      exact ⟨h none,fun i=>h (some i)⟩
  rw [he,←Measure.map_apply (by unfold F; fun_prop) (.univ_pi hU),root_children_law,
    Measure.pi_pi,Fintype.prod_option]
  simp [U,fieldRoot_probability]

theorem root_failure_rec_probability (D : ℕ) (p : ℝ≥0) (hp : p≤1) (E : Set (Address→Bool))
    (hE : MeasurableSet E) :
    (siteVacancyLaw Address p hp {ω | ¬(ω []=true ∧ ∃ i : Fin D,childField ω i.val∉E)}).toReal =
      1-(p:ℝ)+(p:ℝ)*(siteVacancyLaw Address p hp E).toReal^D := by
  have he : {ω : Address→Bool | ¬(ω []=true ∧ ∃ i : Fin D,childField ω i.val∉E)} =
      {ω | ω []=false} ∪ {ω | ω []=true ∧ ∀ i : Fin D,childField ω i.val∈E} := by
    ext ω; cases h:ω [] <;> simp [h]
  rw [he,measure_union,fieldRoot_probability,root_and_all_probability D p hp E hE]
  · simp only [Bool.false_eq_true,if_false]
    rw [ENNReal.toReal_add ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _)))]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,NNReal.coe_sub hp,NNReal.coe_one]
  · exact Set.disjoint_left.mpr (by intro ω h1 h2; have hh := h2.1; simp_all)
  · have he : {ω : Address→Bool | ω []=true ∧ ∀ i : Fin D,childField ω i.val∈E} =
        {ω | ω []=true} ∩ ⋂ i : Fin D,(fun ω=>childField ω i.val) ⁻¹' E := by ext ω; simp
    rw [he]
    exact ((measurableSet_singleton true).preimage (measurable_pi_apply [])).inter
      (MeasurableSet.iInter (fun i : Fin D=>hE.preimage (by unfold childField; fun_prop)))

def depthFailure (D n : ℕ) (p : ℝ≥0) (hp : p≤1) : ℝ :=
  (siteVacancyLaw Address p hp {ω | ¬treeDepth D n ω}).toReal

theorem depthFailure_zero (D : ℕ) (p : ℝ≥0) (hp : p≤1) :
    depthFailure D 0 p hp=1-(p:ℝ) := by
  unfold depthFailure
  have he : {ω : Address→Bool | ¬treeDepth D 0 ω}={ω | ω []=false} := by ext ω; cases h:ω [] <;> simp [treeDepth,h]
  rw [he,fieldRoot_probability]
  simp only [Bool.false_eq_true,if_false,ENNReal.coe_toReal,NNReal.coe_sub hp,NNReal.coe_one]

theorem depthFailure_succ (D n : ℕ) (p : ℝ≥0) (hp : p≤1) :
    depthFailure D (n+1) p hp=1-(p:ℝ)+(p:ℝ)*depthFailure D n p hp^D := by
  unfold depthFailure
  simpa only [treeDepth,mem_setOf_eq,not_not] using root_failure_rec_probability D p hp {ω | ¬treeDepth D n ω} (treeDepth_measurable D n).compl

#print axioms root_and_all_probability
#print axioms depthFailure_succ
end PushyBethe
