import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace HardyChaos
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ : Measure Ω₁} {ν : Measure Ω₂}

noncomputable def orderedMixedProduct {n : ℕ} (γ η : ℝ)
    (X : Fin n→Ω₁→ℝ) (Y : Fin n→Ω₂→ℝ) (z : Ω₁×Ω₂) : ℝ :=
  ∏ i, (γ*X i z.1+η*Y i z.2)

noncomputable def orderedProjectedProduct {n : ℕ} (γ : ℝ)
    (X : Fin n→Ω₁→ℝ) (ω : Ω₁) : ℝ :=
  γ^n*(∏ i, X i ω)

theorem ordered_simple_noise_mixture [IsProbabilityMeasure ν] {n : ℕ}
    (γ η : ℝ) (X : Fin n→Ω₁→ℝ) (Y : Fin n→Ω₂→ℝ)
    (hY : iIndepFun Y ν) (hm : ∀ i,Measurable (Y i))
    (hI : ∀ i,Integrable (Y i) ν) (hZero : ∀ i,(∫ y,Y i y ∂ν)=0) :
    ∀ ω : Ω₁, (∫ y,orderedMixedProduct γ η X Y (ω,y) ∂ν)=orderedProjectedProduct γ X ω := by
  intro ω
  have hh := hY.integral_fun_prod_comp (f:=fun i y => γ*X i ω+η*y)
    (fun i => (hm i).aemeasurable) (fun i => (by fun_prop : Measurable (fun y : ℝ => γ*X i ω+η*y)).aestronglyMeasurable)
  unfold orderedMixedProduct orderedProjectedProduct
  rw [hh]
  have he i : (∫ y,γ*X i ω+η*Y i y ∂ν)=γ*X i ω := by
    rw [integral_add (integrable_const (γ*X i ω)) ((hI i).const_mul η)]
    rw [show (∫ y,η*Y i y ∂ν)=η*(∫ y,Y i y ∂ν) from integral_const_mul _ _,hZero i]
    simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

structure OrderedStepTerm (μ : Measure Ω₁) (ν : Measure Ω₂) where
  degree : ℕ
  coefficient : ℝ
  left : Fin degree→Ω₁→ℝ
  right : Fin degree→Ω₂→ℝ
  rightIndependent : iIndepFun right ν
  rightMeasurable : ∀ i, Measurable (right i)
  rightIntegrable : ∀ i, Integrable (right i) ν
  rightCentered : ∀ i, (∫ y,right i y ∂ν)=0

noncomputable def OrderedStepTerm.mixed (s : OrderedStepTerm μ ν) (γ η : ℝ) (z : Ω₁×Ω₂) : ℝ :=
  s.coefficient*orderedMixedProduct γ η s.left s.right z

noncomputable def OrderedStepTerm.projected (s : OrderedStepTerm μ ν) (γ : ℝ) (x : Ω₁) : ℝ :=
  s.coefficient*orderedProjectedProduct γ s.left x

theorem ordered_simple_noise_mixture_term [IsProbabilityMeasure ν] (s : OrderedStepTerm μ ν) (γ η : ℝ) (x : Ω₁) :
    (∫ y,s.mixed γ η (x,y) ∂ν)=s.projected γ x := by
  unfold OrderedStepTerm.mixed OrderedStepTerm.projected
  rw [integral_const_mul,ordered_simple_noise_mixture γ η s.left s.right
    s.rightIndependent s.rightMeasurable s.rightIntegrable s.rightCentered x]

end HardyChaos
