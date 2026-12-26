import LondonActualManyNeutralFiniteReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- The actual partial gradient is the Riesz representative of the full
Fréchet derivative restricted to the i-th physical electron coordinate. -/
def londonManyPartialGrad (f:(S→E)→ℝ)(i:S)(x:S→E):E:=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ f x).comp (ContinuousLinearMap.single ℝ (fun _:S=>E) i))

lemma london_many_partial_continuous (f:(S→E)→ℝ)(hf:ContDiff ℝ 1 f)(i:S):
    Continuous (londonManyPartialGrad f i):=by
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp ((hf.continuous_fderiv le_rfl).clm_comp continuous_const)

lemma london_many_partial_compact (f:(S→E)→ℝ)(hF:HasCompactSupport f)(i:S):
    HasCompactSupport (londonManyPartialGrad f i):=by
  let g:((S→E)→L[ℝ]ℝ)→E:=fun D=>(InnerProductSpace.toDual ℝ E).symm
    (D.comp (ContinuousLinearMap.single ℝ (fun _:S=>E) i))
  have h0:g 0=0:=by unfold g; rw [ContinuousLinearMap.zero_comp,map_zero]
  exact HasCompactSupport.comp_left (g:=g) (hF.fderiv ℝ) h0

def londonManyRadial (i:S)(x:S→E):E:=londonGroundRadial (x i)
lemma london_many_radial_measurable (i:S):Measurable (londonManyRadial i (E:=E)):=by
  exact (continuous_norm.measurable.inv.smul measurable_id).comp (measurable_pi_apply i)

def londonManyLiteralCov (f:(S→E)→ℝ)(i:S)(x:S→E):E:=
  londonManyPartialGrad f i x+f x•londonManyRadial i x

lemma london_many_literal_cov_memLp (f:(S→E)→ℝ)(hf:ContDiff ℝ 1 f)(hF:HasCompactSupport f)(i:S):
    MemLp (londonManyLiteralCov f i) 2 (londonManyMeasure μ S):=by
  have hV:MemLp (londonManyPartialGrad f i) 2 (londonManyMeasure μ S):=
    (london_many_partial_continuous f hf i).memLp_of_hasCompactSupport (london_many_partial_compact f hF i)
  have hM:MemLp f 2 (londonManyMeasure μ S):=hf.continuous.memLp_of_hasCompactSupport hF
  have hRad:MemLp (fun x:S→E=>f x•londonManyRadial i x) 2 (londonManyMeasure μ S):=by
    apply hM.mono (hM.1.smul (london_many_radial_measurable i).aestronglyMeasurable)
    filter_upwards [] with x
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (london_ground_radial_norm_le (x i))
  exact hV.add hRad

def londonManyLiteralGraph (f:(S→E)→ℝ)(hf:ContDiff ℝ 1 f)(hF:HasCompactSupport f):LondonManyCovariantGraph μ S:=
  ((hf.continuous.memLp_of_hasCompactSupport hF).toLp f,fun i=>(london_many_literal_cov_memLp μ f hf hF i).toLp _)

def londonManyProductWave (f:S→E→ℝ)(x:S→E):ℝ:=∏i,f i (x i)

lemma london_many_product_contDiff (f:S→E→ℝ)(hf:∀i,ContDiff ℝ 1 (f i)):
    ContDiff ℝ 1 (londonManyProductWave f):=by
  unfold londonManyProductWave
  exact contDiff_prod (fun i _=>(hf i).comp (ContinuousLinearMap.proj i : (S→E)→L[ℝ] E).contDiff)

lemma london_many_product_compact (f:S→E→ℝ)(hF:∀i,HasCompactSupport (f i)):
    HasCompactSupport (londonManyProductWave f):=by
  have hC:IsCompact (univ.pi (fun i=>tsupport (f i))):=isCompact_univ_pi (fun i=>hF i)
  apply HasCompactSupport.of_support_subset_isCompact hC
  intro x hx
  rw [mem_univ_pi]
  intro i
  apply subset_tsupport
  intro h
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h)

/-- Exact site derivative of a genuine product wavefunction. -/
theorem actual_london_many_product_partial (f:S→E→ℝ)(hf:∀i,ContDiff ℝ 1 (f i))(i:S)(x:S→E):
    londonManyPartialGrad (londonManyProductWave f) i x=
      (∏k∈Finset.univ.erase i,f k (x k))•londonAtomicGradient (f i) (x i):=by
  let F:=fun k:S=> (fderiv ℝ (f k) (x k)).comp (ContinuousLinearMap.proj k : (S→E)→L[ℝ] E)
  have hD(k:S):HasFDerivAt (fun z:S→E=>f k (z k)) (F k) x:=
    ((hf k).differentiable (by norm_num) (x k)).hasFDerivAt.comp x (ContinuousLinearMap.proj k : (S→E)→L[ℝ] E).hasFDerivAt
  have hG:HasFDerivAt (londonManyProductWave f) (∑k:S,(∏j∈Finset.univ.erase k,f j (x j))•F k) x:=
    HasFDerivAt.finset_prod (fun k _=>hD k)
  apply (InnerProductSpace.toDual ℝ E).injective
  unfold londonManyPartialGrad
  rw [LinearIsometryEquiv.apply_symm_apply,hG.fderiv,map_smul]
  unfold londonAtomicGradient
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp [F,ContinuousLinearMap.single_apply]
  · intro k _ hk
    simp [F,ContinuousLinearMap.single_apply,hk]
  · simp

/-- The actual compact C¹ product and the native tensor graph are
identical, including each unsmoothed covariant gradient. -/
theorem actual_london_many_literal_tensor_graph (f:S→E→ℝ)(hf:∀i,ContDiff ℝ 1 (f i))(hF:∀i,HasCompactSupport (f i)):
    londonManyLiteralGraph μ (londonManyProductWave f) (london_many_product_contDiff f hf) (london_many_product_compact f hF)=
      londonManyTensorGraph μ (fun i=>londonAtomicLiteralGraph μ (f i) (hf i) (hF i)):=by
  let u:=fun i:S=>londonAtomicLiteralGraph μ (f i) (hf i) (hF i)
  have hMass:∀ᵐx ∂londonManyMeasure μ S,∀i:S,(u i).1 (x i)=f i (x i):=by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae ((hf i).continuous.memLp_of_hasCompactSupport (hF i)).coeFn_toLp
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [hMass, (london_many_product_contDiff f hf).continuous.memLp_of_hasCompactSupport (london_many_product_compact f hF) |>.coeFn_toLp,
      london_many_scalar_product_ae μ (fun i=>(u i).1)] with x h1 h2 h3
    change _=(londonManyScalarProduct μ (fun i=>(u i).1)) x
    unfold londonManyLiteralGraph
    simp only
    rw [h2,h3]
    exact Finset.prod_congr rfl (fun i _=>(h1 i).symm)
  · funext i
    apply Lp.ext
    have hGrad:∀ᵐx ∂londonManyMeasure μ S,(u i).2 (x i)=londonAtomicGradient (f i) (x i):=
      (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae (london_atomic_grad_memLp μ (f i) (hf i) (hF i)).coeFn_toLp
    have hCov:∀ᵐx ∂londonManyMeasure μ S,londonAtomicCovCLM μ (u i) (x i)=(u i).2 (x i)+(u i).1 (x i)•londonGroundRadial (x i):=
      (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae (london_atomic_cov_ae μ (u i))
    filter_upwards [hMass,hGrad,hCov,
      (london_many_literal_cov_memLp μ (londonManyProductWave f) (london_many_product_contDiff f hf) (london_many_product_compact f hF) i).coeFn_toLp,
      london_many_mixed_ae μ (fun k=>(u k).1) i (londonAtomicCovCLM μ (u i))] with x h1 h2 h3 h4 h5
    change _=londonManyMixedLp μ (fun k=>(u k).1) i (londonAtomicCovCLM μ (u i)) x
    unfold londonManyLiteralGraph
    simp only
    rw [h4,h5]
    unfold londonManyLiteralCov londonManyMixedProduct londonManyRadial
    rw [h3,h2,h1 i]
    rw [actual_london_many_product_partial f hf i x,smul_add,smul_smul]
    have hProd:(∏k∈Finset.univ.erase i,(u k).1 (x k))=∏k∈Finset.univ.erase i,f k (x k):=
      Finset.prod_congr rfl (fun k _=>h1 k)
    rw [hProd]
    unfold londonManyProductWave
    rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]

#print axioms actual_london_many_literal_tensor_graph
end
end LondonLower
