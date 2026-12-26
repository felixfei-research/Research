import LondonActualAtomicReflectionSplit
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma london_split_globally_odd (u:E≃ₗᵢ[ℝ] E)(f:E→ℝ)(hOdd:∀x,f (-x)= -f x):
    (∀x,londonReflectionPlus u f (-x)= -londonReflectionPlus u f x) ∧
    (∀x,londonReflectionMinus u f (-x)= -londonReflectionMinus u f x):=by
  constructor <;> intro x <;> simp only [londonReflectionPlus,londonReflectionMinus,map_neg,hOdd] <;> ring

lemma london_split_involution (u:E≃ₗᵢ[ℝ] E)(hu:∀x,u (u x)=x)(f:E→ℝ):
    (∀x,londonReflectionPlus u f (u x)=londonReflectionPlus u f x) ∧
    (∀x,londonReflectionMinus u f (u x)= -londonReflectionMinus u f x):=by
  constructor <;> intro x <;> simp only [londonReflectionPlus,londonReflectionMinus,hu] <;> ring

lemma london_line_even_odd_plane (e:E)(he:‖e‖=1)(f:E→ℝ)(hOdd:∀x,f (-x)= -f x)
    (hEven:∀x,f (londonLineReflection e x)=f x):∀x,inner ℝ e x=0→f x=0:=by
  intro x hx
  have H:=hEven x
  rw [london_line_reflection_plane e x he hx,hOdd] at H
  linarith only [H]

/-- Actual arbitrary inversion-odd compact C¹ orbital has shifted
hydrogen gap at least 3/8. The proof decomposes two commuting line
reflections, with the residual odd-odd line character necessarily
line-even under the third, so every normalized piece is covered by
the true plane-node gap. No hydrogen spectral-gap input remains. -/
theorem actual_london_hydrogen_odd_gap
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f){R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→f x=0)
    (hOdd:∀x,f (-x)= -f x):
    (3/8:ℝ)*(∫x:E,(f x)^2 ∂μ)≤londonAtomicForm μ b f:=by
  let c:OrthonormalBasis (Fin 3) ℝ E:=(stdOrthonormalBasis ℝ E).reindex (finCongr hDim)
  let u:=londonLineReflection (c 0)
  let v:=londonLineReflection (c 1)
  let w:=londonLineReflection (c 2)
  have hu:∀x,u (u x)=x:=london_line_reflection_inv _
  have hv:∀x,v (v x)=x:=london_line_reflection_inv _
  have hUV:∀x,u (v x)=w x ∧ v (u x)=w x:=actual_london_line_reflection_product c
  let a:=londonReflectionPlus u f
  let z:=londonReflectionMinus u f
  let d:=londonReflectionPlus v z
  let p:=londonReflectionMinus v z
  obtain ⟨ha,hz,haS,hzS⟩:=london_reflection_smooth_support u f hf hSupp
  obtain ⟨hd,hp,hdS,hpS⟩:=london_reflection_smooth_support v z hz hzS
  obtain ⟨haOdd,hzOdd⟩:=london_split_globally_odd u f hOdd
  obtain ⟨hdOdd,hpOdd⟩:=london_split_globally_odd v z hzOdd
  obtain ⟨haU,hzU⟩:=london_split_involution u hu f
  obtain ⟨hdV,hpV⟩:=london_split_involution v hv z
  have hzU0:∀x,z (u x)= -z x:=hzU
  have hpV0:∀x,p (v x)= -p x:=hpV
  have hpU:∀x,p (u x)= -p x:=by
    intro x
    unfold p londonReflectionMinus
    rw [hzU0,show v (u x)=u (v x) from (hUV x).2.trans (hUV x).1.symm,hzU0]
    ring
  have hpW:∀x,p (w x)=p x:=by
    intro x
    rw [←(hUV x).1,hpU,hpV0,neg_neg]
  have hA:=actual_london_hydrogen_plane_odd_gap μ hDim b (c 0) (c.orthonormal.norm_eq_one _) a (londonAtomicGradient a) ha.continuous
    (london_atomic_gradient_actual a ha).1 (london_atomic_gradient_actual a ha).2 hR haS
    (london_line_even_odd_plane (c 0) (c.orthonormal.norm_eq_one _) a haOdd haU)
  have hD:=actual_london_hydrogen_plane_odd_gap μ hDim b (c 1) (c.orthonormal.norm_eq_one _) d (londonAtomicGradient d) hd.continuous
    (london_atomic_gradient_actual d hd).1 (london_atomic_gradient_actual d hd).2 hR hdS
    (london_line_even_odd_plane (c 1) (c.orthonormal.norm_eq_one _) d hdOdd hdV)
  have hP:=actual_london_hydrogen_plane_odd_gap μ hDim b (c 2) (c.orthonormal.norm_eq_one _) p (londonAtomicGradient p) hp.continuous
    (london_atomic_gradient_actual p hp).1 (london_atomic_gradient_actual p hp).2 hR hpS
    (london_line_even_odd_plane (c 2) (c.orthonormal.norm_eq_one _) p hpOdd hpW)
  obtain ⟨hE0,hM0⟩:=actual_london_atomic_reflection_split μ hDim b u f hf hR hSupp
  obtain ⟨hE1,hM1⟩:=actual_london_atomic_reflection_split μ hDim b v z hz hR hzS
  change londonAtomicForm μ b a+londonAtomicForm μ b z=londonAtomicForm μ b f at hE0
  change (∫x:E,(a x)^2 ∂μ)+(∫x:E,(z x)^2 ∂μ)=∫x:E,(f x)^2 ∂μ at hM0
  change londonAtomicForm μ b d+londonAtomicForm μ b p=londonAtomicForm μ b z at hE1
  change (∫x:E,(d x)^2 ∂μ)+(∫x:E,(p x)^2 ∂μ)=∫x:E,(z x)^2 ∂μ at hM1
  linarith only [hA,hD,hP,hE0,hE1,hM0,hM1]

#print axioms actual_london_hydrogen_odd_gap
end
end LondonLower
