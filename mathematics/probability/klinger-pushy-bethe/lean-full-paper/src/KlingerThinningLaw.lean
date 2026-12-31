import KlingerHeterogeneous

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def boolRows {α : Type*} (x : α×α) (b : Bool) : α := if b then x.2 else x.1

theorem boolRows_measurable {α : Type*} [MeasurableSpace α] : Measurable (boolRows (α:=α)) := by
  apply measurable_pi_lambda
  intro b; cases b <;> simp [boolRows] <;> fun_prop

theorem boolRows_law {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).map boolRows=Measure.pi (fun b : Bool=>if b then ν else μ) := by
  letI (b : Bool) : SigmaFinite (if b then ν else μ) := by cases b <;> simp <;> infer_instance
  symm
  apply Measure.pi_eq
  intro t ht
  rw [Measure.map_apply boolRows_measurable (.univ_pi ht)]
  have he : boolRows ⁻¹' Set.univ.pi t=t false ×ˢ t true := by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · exact fun h=>⟨h false,h true⟩
    · rintro ⟨hf,ht⟩ (_|_) <;> assumption
  rw [he,Measure.prod_prod]
  simp [mul_comm]

def markField (w : (Address→Bool)×(Address→Bool)) : Address→Bool :=
  fun a=>w.1 a && w.2 a

theorem and_bernoulli (p q : ℝ≥0) (hp : p≤1) (hq : q≤1) :
    (Measure.pi (fun b : Bool=>vacancyBernoulli (if b then q else p) (by cases b <;> assumption))).map
      (fun f : Bool→Bool=>f false && f true)=vacancyBernoulli (p*q) (mul_le_one₀ hp q.coe_nonneg hq) := by
  let h : p*q≤1 := mul_le_one₀ hp q.coe_nonneg hq
  let μ := Measure.pi (fun b : Bool=>vacancyBernoulli (if b then q else p) (by cases b <;> assumption))
  let ν := μ.map (fun f : Bool→Bool=>f false && f true)
  have hm : Measurable (fun f : Bool→Bool=>f false && f true) := by fun_prop
  haveI : IsProbabilityMeasure ν := by unfold ν; exact Measure.isProbabilityMeasure_map hm.aemeasurable
  have ht : ν {true}=(p*q:ℝ≥0) := by
    unfold ν
    rw [Measure.map_apply hm (measurableSet_singleton true)]
    have he : (fun f : Bool→Bool=>f false && f true) ⁻¹' {true}=Set.univ.pi (fun _=>{true}) := by
      ext f; simp
    rw [he]
    unfold μ
    rw [Measure.pi_pi]
    simp [Fintype.prod_bool,vacancy_bernoulli_singleton, mul_comm]
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have h1 := measure_add_measure_compl (μ:=ν) (measurableSet_singleton true)
    have he : ({true}:Set Bool)ᶜ={false} := by ext x; cases x <;> simp
    rw [he,measure_univ,ht] at h1
    have he' := ENNReal.eq_sub_of_add_eq (ENNReal.coe_ne_top : (↑(p*q):ℝ≥0∞)≠⊤) ((add_comm (ν {false}) (↑(p*q):ℝ≥0∞)).trans h1)
    rw [vacancy_bernoulli_singleton]
    simp only [Bool.false_eq_true,if_false]
    exact he'.trans (ENNReal.coe_sub).symm
  · simpa only [vacancy_bernoulli_singleton,if_true] using ht

#print axioms boolRows_law
#print axioms and_bernoulli
end PushyBethe
