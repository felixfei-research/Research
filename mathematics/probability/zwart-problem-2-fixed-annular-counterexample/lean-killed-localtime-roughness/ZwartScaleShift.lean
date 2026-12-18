import ZwartIndependent
open MeasureTheory Set
open scoped ENNReal
namespace ZwartRough

theorem shift_union {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0<c) (a : ℝ)
    (h : (1/3072:ℝ)≤(μ.prod μ).real {z:ℝ×ℝ | c<(z.1-z.2)^2}) :
    (1/6144:ℝ)≤μ.real {x | Real.sqrt c/2< |x+a| } := by
  let E := {x | Real.sqrt c/2< |x+a| }
  let G := {z:ℝ×ℝ | c<(z.1-z.2)^2}
  have hsub : G⊆(E ×ˢ univ) ∪ (univ ×ˢ E) := by
    intro z hz
    by_contra hno
    have h1 : |z.1+a|≤Real.sqrt c/2 := le_of_not_gt (fun hh=>hno (Or.inl ⟨hh,mem_univ _⟩))
    have h2 : |z.2+a|≤Real.sqrt c/2 := le_of_not_gt (fun hh=>hno (Or.inr ⟨mem_univ _,hh⟩))
    have h3 : |z.1-z.2|≤Real.sqrt c := calc
      _ = |(z.1+a)-(z.2+a)| := by congr 1; ring
      _ ≤ |z.1+a|+|z.2+a| := abs_sub _ _
      _ ≤ _ := by linarith
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs,Real.sq_sqrt hc.le] at h4
    exact (not_lt_of_ge h4) hz
  have hval : μ.real E + μ.real E ≥ (μ.prod μ).real G := by
    apply (measureReal_mono hsub).trans
    apply (measureReal_union_le _ _).trans
    simp only [measureReal_def,Measure.prod_prod,measure_univ,mul_one,one_mul,le_rfl]
  change (1/3072:ℝ)≤(μ.prod μ).real G at h
  change (1/6144:ℝ)≤μ.real E
  linarith

/-- Kac moment data for the two marked sites of the killed one-sided stable process. -/
structure KilledIncrementMoments (μ : Measure ℝ) (A δ b : ℝ) : Prop where
  first_integrable : Integrable (fun x : ℝ=>x) μ
  second_integrable : Integrable (fun x : ℝ=>x^2) μ
  fourth_integrable : Integrable (fun x : ℝ=>x^4) μ
  first : (∫ x,x ∂μ)=(markedIter A δ b 1).1
  second : (∫ x,x^2 ∂μ)=2*(markedIter A δ b 2).1
  fourth : (∫ x,x^4 ∂μ)=24*(markedIter A δ b 4).1

theorem killed_increment_uniform_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A δ b : ℝ} (hb : 0<b) (hAb : b≤A) (hd : |δ|≤b)
    (hM : KilledIncrementMoments μ A δ b) (a : ℝ) :
    (1/6144:ℝ)≤μ.real {x | Real.sqrt (A*b)/2< |x+a| } := by
  have hA : 0<A := hb.trans_le hAb
  obtain ⟨hI,hI4,hD,hD4⟩ := independent_difference hM.first_integrable
    hM.second_integrable hM.fourth_integrable
  have hE : 2*(A*b)≤∫ x : ℝ×ℝ,(x.1-x.2)^2 ∂μ.prod μ := by
    rw [hD,hM.first,hM.second]
    nlinarith [var_lower (δ:=δ) hb.le hAb]
  have hQ : (∫ x : ℝ×ℝ,((x.1-x.2)^2)^2 ∂μ.prod μ) ≤ 3072*(A*b)^2 := by
    simp only [←pow_mul] at *
    norm_num at hD4 ⊢
    calc
      _ ≤ 16*(∫ x,x^4 ∂μ) := hD4
      _ ≤ _ := by
        rw [hM.fourth]
        nlinarith [fourth_upper_abs hA.le hb.le hAb hd]
  have hu : Measurable (fun x : ℝ×ℝ=>(x.1-x.2)^2) := by fun_prop
  have hh := second_fourth_tail (μ.prod μ) (fun x=>(x.1-x.2)^2) hu hI
      (by simpa only [←pow_mul, show (2:ℕ)*2=4 by decide] using hI4)
      (mul_pos hA hb) hE hQ
  exact shift_union (mul_pos hA hb) a hh
end ZwartRough
