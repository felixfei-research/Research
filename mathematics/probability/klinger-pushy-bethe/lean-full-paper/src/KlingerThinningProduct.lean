import KlingerThinningLaw

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def boolParam (p q : ℝ≥0) (b : Bool) : ℝ≥0 := if b then q else p

theorem boolParam_le (p q : ℝ≥0) (hp : p≤1) (hq : q≤1) (b : Bool) : boolParam p q b≤1 := by
  cases b <;> simpa [boolParam]

theorem and_field_law (p q : ℝ≥0) (hp : p≤1) (hq : q≤1) :
    ((siteVacancyLaw Address p hp).prod (siteVacancyLaw Address q hq)).map markField =
      siteVacancyLaw Address (p*q) (mul_le_one₀ hp q.coe_nonneg hq) := by
  let μ (i : Bool×Address) := vacancyBernoulli (boolParam p q i.1) (boolParam_le p q hp hq i.1)
  let μ' (i : Address×Bool) := μ (i.2,i.1)
  haveI (i : Bool×Address) : IsProbabilityMeasure (μ i) := by unfold μ; infer_instance
  haveI (i : Address×Bool) : IsProbabilityMeasure (μ' i) := by unfold μ'; infer_instance
  let A := (siteVacancyLaw Address p hp).prod (siteVacancyLaw Address q hq)
  let B := Measure.infinitePi (fun i : Bool=>Measure.infinitePi (fun j : Address=>μ (i,j)))
  have hAB : A.map boolRows=B := by
    unfold A B
    rw [Measure.infinitePi_eq_pi,boolRows_law]
    congr
    funext b
    cases b <;> simp [siteVacancyLaw,μ,boolParam]
  let F : (Bool×Address→Bool)→Address×Bool→Bool := fun w i=>w (i.2,i.1)
  have hF : Measurable F := by unfold F; fun_prop
  have hswap : (Measure.infinitePi μ).map F=Measure.infinitePi μ' := by
    exact Measure.infinitePi_map_piCongrLeft (μ:=μ') (Equiv.prodComm Bool Address)
  let combine (f : Address→Bool→Bool) (a : Address) := f a false && f a true
  have hcombine : Measurable combine := by unfold combine; fun_prop
  have hfinal : (Measure.infinitePi (fun i : Address=>Measure.infinitePi (fun j : Bool=>μ' (i,j)))).map combine =
      siteVacancyLaw Address (p*q) (mul_le_one₀ hp q.coe_nonneg hq) := by
    unfold combine siteVacancyLaw
    rw [Measure.infinitePi_map_pi (fun i : Address=>Measure.infinitePi (fun j : Bool=>μ' (i,j))) (f:=fun (_:Address) (g:Bool→Bool)=>g false && g true) (fun _=>by fun_prop)]
    congr
    funext i
    rw [Measure.infinitePi_eq_pi]
    exact and_bernoulli p q hp hq
  calc A.map markField = (((A.map boolRows).map flattenField).map F |>.map curryField).map combine := by
        rw [Measure.map_map hcombine curryField_measurable,Measure.map_map (hcombine.comp curryField_measurable) hF,
          Measure.map_map ((hcombine.comp curryField_measurable).comp hF) flattenField_measurable,
          Measure.map_map (((hcombine.comp curryField_measurable).comp hF).comp flattenField_measurable) boolRows_measurable]
        rfl
    _ = _ := by
      rw [hAB,flattenHeterogeneous_law μ,hswap,curryHeterogeneous_law μ',hfinal]

#print axioms and_field_law
end PushyBethe
