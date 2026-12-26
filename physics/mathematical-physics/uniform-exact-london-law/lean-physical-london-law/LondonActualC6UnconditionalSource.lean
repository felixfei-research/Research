import LondonActualC6SourceClosure
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

lemma london_x_abs_x_derivative (x:ℝ):
    HasDerivAt (fun t:ℝ=>t*|t|) (2*|x|) x:=by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [abs_of_neg h]
    have hd:HasDerivAt (fun t:ℝ=> -(t^2)) (2*(-x)) x:=by convert ((hasDerivAt_id x).pow 2).neg using 1 <;> simp only [id_eq] <;> ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with t ht
    rw [abs_of_neg ht];ring
  · subst x
    rw [abs_zero,mul_zero,hasDerivAt_iff_tendsto_slope]
    have heq:slope (fun t:ℝ=>t*|t|) 0=(fun t:ℝ=>|t|):=by
      funext t
      by_cases ht:t=0
      · subst t;simp
      · rw [slope_def_field];simp only [zero_mul,sub_zero];field_simp
    rw [heq]
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:={0}ᶜ) (continuous_abs.continuousAt (x:= (0:ℝ))).tendsto
  · rw [abs_of_pos h]
    have hd:HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by convert (hasDerivAt_id x).pow 2 using 1 <;> simp only [id_eq] <;> ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with t ht
    rw [abs_of_pos ht];ring

def londonPositivePartSquare (t:ℝ):ℝ:=(t^2+t*|t|)/2

lemma london_positive_part_square_cd:ContDiff ℝ 1 londonPositivePartSquare:=by
  have hd:∀x:ℝ,HasDerivAt londonPositivePartSquare (x+|x|) x:=by
    intro x
    unfold londonPositivePartSquare
    convert (((hasDerivAt_id x).pow 2).add (london_x_abs_x_derivative x)).div_const 2 using 1 <;> simp only [id_eq] <;> ring
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x=>(hd x).differentiableAt,?_⟩
  have heq:deriv londonPositivePartSquare=(fun x:ℝ=>x+|x|):=funext (fun x=>(hd x).deriv)
  rw [heq]
  exact continuous_id.add continuous_abs

def londonExplicitSourceCutoff (t:ℝ):ℝ:=londonPositivePartSquare (1-t^2)

lemma london_explicit_source_cutoff_properties:
    ContDiff ℝ 1 londonExplicitSourceCutoff ∧
    (∀t,0≤londonExplicitSourceCutoff t) ∧
    (∀t,londonExplicitSourceCutoff t≤1) ∧ londonExplicitSourceCutoff 0=1 ∧
    (∀t≥(1:ℝ),londonExplicitSourceCutoff t=0):=by
  have heq:∀u:ℝ,0≤u→londonPositivePartSquare u=u^2:=by
    intro u hu;unfold londonPositivePartSquare;rw [abs_of_nonneg hu];ring
  have hzero:∀u:ℝ,u≤0→londonPositivePartSquare u=0:=by
    intro u hu;unfold londonPositivePartSquare;rw [abs_of_nonpos hu];ring
  refine ⟨london_positive_part_square_cd.comp (contDiff_const.sub (contDiff_id.pow 2)),?_,?_,?_,?_⟩
  · intro t
    unfold londonExplicitSourceCutoff
    by_cases H:0≤1-t^2
    · rw [heq _ H]; positivity
    · rw [hzero _ (le_of_not_ge H)]
  · intro t
    unfold londonExplicitSourceCutoff
    by_cases H:0≤1-t^2
    · rw [heq _ H];have H1:1-t^2≤1:=by linarith [sq_nonneg t]
      simpa using pow_le_pow_left₀ H H1 2
    · rw [hzero _ (le_of_not_ge H)];norm_num
  · norm_num [londonExplicitSourceCutoff,londonPositivePartSquare]
  · intro t ht; unfold londonExplicitSourceCutoff; apply hzero; nlinarith

/-- The actual dipole source admits explicit compact odd-odd C¹
approximation, with no density or cutoff-existence assumption. -/
theorem actual_london_c6_source_closure_unconditional
    (hDim:Module.finrank ℝ E=3)(b:I→E)(e:E)(he:‖e‖=1):
    ∀ε:ℝ,0<ε→∃ψ:LondonCompactOddPair E,
      ‖londonC6SourceLp μ hDim e he-londonCorePairLp μ hDim b ψ‖<ε:=by
  obtain ⟨hχ,hχ0,hχ1,hχat,hχout⟩:=london_explicit_source_cutoff_properties
  exact actual_london_c6_source_core_closure μ hDim b e he _ hχ hχ0 hχ1 hχat hχout

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- No extra physical source closure is needed for the Riesz C6
positivity/bound: the actual source closure has now been proven. -/
theorem actual_london_c6_coefficient_positive_from_core
    (hDim:Module.finrank ℝ E=3)(b:I→E)(e:E)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ))(embed:LondonCompactOddPair E→H)
    (hGap:∀v:H,‖J v‖^2≤(4/3:ℝ)*‖v‖^2)
    (hEmbed:∀ψ,J (embed ψ)=londonCorePairLp μ hDim b ψ):
    0<londonC6FormCoefficient μ hDim e he J ∧
      londonC6FormCoefficient μ hDim e he J≤192:=by
  apply actual_london_c6_form_coefficient_positive_bound μ hDim e he J hGap
  intro ε hε
  obtain ⟨ψ,hψ⟩:=actual_london_c6_source_closure_unconditional μ hDim b e he ε hε
  exact ⟨embed ψ,by simpa only [hEmbed] using hψ⟩

#print axioms actual_london_c6_source_closure_unconditional
#print axioms actual_london_c6_coefficient_positive_from_core
end
end LondonLower
