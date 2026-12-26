import LondonActualManyProductGraph
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

def londonManyShellWeight (i:S)(W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ):
    Lp ℝ 2 (londonManyMeasure μ S)→L[ℝ] Lp ℝ 2 (londonManyMeasure μ S):=
  londonBoundedScalarCLM _ (fun x:S→E=>Real.sqrt (W (x i)))
    (Real.continuous_sqrt.measurable.comp (hW.comp (measurable_pi_apply i))) (Real.sqrt_nonneg δ)
    (fun x=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hB (x i)).2)

lemma london_many_shell_ae (i:S)(W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)
    (f:Lp ℝ 2 (londonManyMeasure μ S)):
    ∀ᵐx ∂londonManyMeasure μ S,londonManyShellWeight μ i W hW hδ hB f x=Real.sqrt (W (x i))*f x:=
  (london_bounded_scalar_multiplier_memLp _ (fun x:S→E=>Real.sqrt (W (x i)))
    (Real.continuous_sqrt.measurable.comp (hW.comp (measurable_pi_apply i))) (Real.sqrt_nonneg δ)
    (fun x=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hB (x i)).2) f).coeFn_toLp

/-- Actual site shell multiplier preserves finite tensor structure:
only the specified local factor is multiplied, in the true product Haar L². -/
theorem actual_london_many_shell_tensor (i:S)(W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)
    (f:S→Lp ℝ 2 μ):
    londonManyShellWeight μ i W hW hδ hB (londonManyScalarProduct μ f)=
      londonManyScalarProduct μ (Function.update f i (londonNeutralShellWeightCLM μ W hW hδ hB (f i))):=by
  let M:=londonNeutralShellWeightCLM μ W hW hδ hB
  let g:=Function.update f i (M (f i))
  have hLocal:∀ᵐz:E ∂μ,M (f i) z=Real.sqrt (W z)*f i z:=
    (london_bounded_scalar_multiplier_memLp μ (fun x:E=>Real.sqrt (W x)) (Real.continuous_sqrt.measurable.comp hW)
      (Real.sqrt_nonneg δ) (fun x=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hB x).2) (f i)).coeFn_toLp
  have hSite:∀ᵐx:S→E ∂londonManyMeasure μ S,M (f i) (x i)=Real.sqrt (W (x i))*f i (x i):=
    (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae hLocal
  apply Lp.ext
  filter_upwards [london_many_shell_ae μ i W hW hδ hB (londonManyScalarProduct μ f),london_many_scalar_product_ae μ f,
    london_many_scalar_product_ae μ g,hSite] with x h1 h2 h3 h4
  change _=londonManyScalarProduct μ g x
  rw [h1,h2,h3,←Finset.mul_prod_erase _ (fun k=>f k (x k)) (Finset.mem_univ i),←Finset.mul_prod_erase _ (fun k=>g k (x k)) (Finset.mem_univ i)]
  have hG:∏k∈Finset.univ.erase i,g k (x k)=∏k∈Finset.univ.erase i,f k (x k):=by
    apply Finset.prod_congr rfl;intro k hk;simp [g,Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hG,show g i=M (f i) from Function.update_self i _ _,h4]
  ring

/-- True manybody shifted neutral bilinear form in the physical covariant
H1 graph; negative shell and ground-energy shifts are bounded L² forms. -/
def londonManyNeutralBilinear (W:S→E→ℝ)(hW:∀i,Measurable (W i))(δ:S→ℝ)(hδ:∀i,0≤δ i)
    (hB:∀i x,0≤W i x ∧ W i x≤δ i)(e:S→ℝ)(u v:LondonManyCovariantGraph μ S):ℝ:=
  ∑i,((1/2:ℝ)*⟪u.2 i,v.2 i⟫_ℝ-
    ⟪londonManyShellWeight μ i (W i) (hW i) (hδ i) (hB i) u.1,
      londonManyShellWeight μ i (W i) (hW i) (hδ i) (hB i) v.1⟫_ℝ-e i*⟪u.1,v.1⟫_ℝ)

/-- For arbitrary local graph vectors, the true full manybody shifted neutral
form factors in one active coordinate and every spectator contributes its
actual mass overlap. No finite matrix-form equality is assumed. -/
theorem actual_london_many_tensor_neutral_bilinear (W:S→E→ℝ)(hW:∀i,Measurable (W i))(δ:S→ℝ)(hδ:∀i,0≤δ i)
    (hB:∀i x,0≤W i x ∧ W i x≤δ i)(e:S→ℝ)(u v:S→LondonAtomicH1Graph μ):
    londonManyNeutralBilinear μ W hW δ hδ hB e (londonManyTensorGraph μ u) (londonManyTensorGraph μ v)=
      ∑i,(londonNeutralBilinear μ (W i) (hW i) (hδ i) (hB i) (u i) (v i)-e i*⟪(u i).1,(v i).1⟫_ℝ)*
        ∏j∈Finset.univ.erase i,⟪(u j).1,(v j).1⟫_ℝ:=by
  unfold londonManyNeutralBilinear londonManyTensorGraph
  simp only
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_london_many_mixed_product_inner,actual_london_many_shell_tensor,actual_london_many_shell_tensor,
    actual_london_many_scalar_product_inner,actual_london_many_scalar_product_inner]
  let f:=fun j:S=>(u j).1
  let g:=fun j:S=>(v j).1
  let M:=londonNeutralShellWeightCLM μ (W i) (hW i) (hδ i) (hB i)
  have hP:(∏j,⟪Function.update f i (M (f i)) j,Function.update g i (M (g i)) j⟫_ℝ)=
      ⟪M (f i),M (g i)⟫_ℝ*(∏j∈Finset.univ.erase i,⟪f j,g j⟫_ℝ):=by
    rw [←Finset.mul_prod_erase _ (fun j=>⟪Function.update f i (M (f i)) j,Function.update g i (M (g i)) j⟫_ℝ) (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj;simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (1/2:ℝ)*(⟪londonAtomicCovCLM μ (u i),londonAtomicCovCLM μ (v i)⟫_ℝ*∏j∈Finset.univ.erase i,⟪f j,g j⟫_ℝ)-
    (∏j,⟪Function.update f i (M (f i)) j,Function.update g i (M (g i)) j⟫_ℝ)-e i*(∏j,⟪f j,g j⟫_ℝ)=_
  rw [hP,←Finset.mul_prod_erase _ (fun j=>⟪f j,g j⟫_ℝ) (Finset.mem_univ i)]
  unfold londonNeutralBilinear M f g
  ring

#print axioms actual_london_many_shell_tensor
#print axioms actual_london_many_tensor_neutral_bilinear
end
end LondonLower
