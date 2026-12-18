import HardyOrderedSimple

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators
namespace HardyChaos
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ : Measure Ω₁} {ν : Measure Ω₂}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem gaussian_product_mixture {X : Ω₁→ℝ} {Y : Ω₂→ℝ}
    (hx : Measurable X) (hy : Measurable Y) {v : ℝ≥0}
    (hX : μ.map X=gaussianReal 0 v) (hY : ν.map Y=gaussianReal 0 v)
    (γ η : ℝ) (hunit : γ^2+η^2=1) :
    (μ.prod ν).map (fun z : Ω₁×Ω₂ => γ*X z.1+η*Y z.2)=gaussianReal 0 v := by
  have hL : (μ.prod ν).map (fun z : Ω₁×Ω₂ => X z.1)=gaussianReal 0 v := by
    rw [← Function.comp_def,← Measure.map_map hx measurable_fst,Measure.map_fst_prod,
      measure_univ,one_smul,hX]
  have hR : (μ.prod ν).map (fun z : Ω₁×Ω₂ => Y z.2)=gaussianReal 0 v := by
    rw [← Function.comp_def,← Measure.map_map hy measurable_snd,Measure.map_snd_prod,
      measure_univ,one_smul,hY]
  have hI := indepFun_prod (μ:=μ) (ν:=ν) (show Measurable (fun x => γ*X x) by fun_prop)
    (show Measurable (fun y => η*Y y) by fun_prop)
  have hL' : (μ.prod ν).map (fun z : Ω₁×Ω₂ => γ*X z.1) =
      gaussianReal (γ*0) (⟨γ^2,sq_nonneg γ⟩*v) := by
    rw [show (fun z : Ω₁×Ω₂ => γ*X z.1)= (fun y : ℝ => γ*y) ∘ (fun z => X z.1) from rfl,
      ← Measure.map_map (show Measurable (fun y : ℝ => γ*y) by fun_prop)
        (show Measurable (fun z : Ω₁×Ω₂ => X z.1) from hx.comp measurable_fst),hL,gaussianReal_map_const_mul]
  have hR' : (μ.prod ν).map (fun z : Ω₁×Ω₂ => η*Y z.2) =
      gaussianReal (η*0) (⟨η^2,sq_nonneg η⟩*v) := by
    rw [show (fun z : Ω₁×Ω₂ => η*Y z.2)= (fun y : ℝ => η*y) ∘ (fun z => Y z.2) from rfl,
      ← Measure.map_map (show Measurable (fun y : ℝ => η*y) by fun_prop)
        (show Measurable (fun z : Ω₁×Ω₂ => Y z.2) from hy.comp measurable_snd),hR,gaussianReal_map_const_mul]
  have hh := gaussianReal_add_gaussianReal_of_indepFun hI hL' hR' 
  rw [mul_zero,mul_zero,add_zero] at hh
  convert hh using 2
  apply NNReal.eq
  push_cast
  nlinarith only [congrArg (fun x : ℝ => x*(v:ℝ)) hunit]

theorem finite_gaussian_noise_probes {n : ℕ}
    (X : Fin n→Ω₁→ℝ) (Y : Fin n→Ω₂→ℝ)
    (hX : ∀ j,Measurable (X j)) (hY : ∀ j,Measurable (Y j))
    (γ : ℝ) (hγ : γ^2≤1) (v : (Fin n→ℝ)→ℝ≥0)
    (hL : ∀ c, μ.map (fun x => ∑ j,c j*X j x)=gaussianReal 0 (v c))
    (hR : ∀ c, ν.map (fun y => ∑ j,c j*Y j y)=gaussianReal 0 (v c)) :
    ∀ c, (μ.prod ν).map (fun z : Ω₁×Ω₂ =>
      ∑ j,c j*(γ*X j z.1+Real.sqrt (1-γ^2)*Y j z.2))=gaussianReal 0 (v c) := by
  intro c
  have hmla : Measurable (fun x => ∑ j,c j*X j x) :=
    Finset.measurable_fun_sum _ (fun i _ => (hX i).const_mul (c i))
  have hmra : Measurable (fun y => ∑ j,c j*Y j y) :=
    Finset.measurable_fun_sum _ (fun i _ => (hY i).const_mul (c i))
  have hh := gaussian_product_mixture hmla hmra (hL c) (hR c) γ (Real.sqrt (1-γ^2))
    (by rw [Real.sq_sqrt (sub_nonneg.mpr hγ)]; ring)
  convert hh using 2
  funext z
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end HardyChaos
