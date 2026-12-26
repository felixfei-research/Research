import LondonActualManyLiteralGraph
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- Actual compact C¹ functions supported strictly inside the product of
the local physical Dirichlet balls. This defines the genuine core
independently of any finite spectral or product family. -/
def londonManyCore (ℓ:S→ℝ):Submodule ℝ ((S→E)→ℝ) where
  carrier:={f|ContDiff ℝ 1 f ∧ ∃r:S→ℝ,(∀i,r i<ℓ i) ∧ ∀x i,r i≤‖x i‖→f x=0}
  zero_mem':=⟨contDiff_const,fun i=>ℓ i-1,fun i=>by linarith,fun _ _ _=>rfl⟩
  add_mem':=by
    intro f g hf hg
    obtain ⟨hfC,r,hr,hR⟩:=hf
    obtain ⟨hgC,t,ht,hT⟩:=hg
    refine ⟨hfC.add hgC,fun i=>max (r i) (t i),fun i=>max_lt (hr i) (ht i),?_⟩
    intro x i hx
    simp [hR x i ((le_max_left _ _).trans hx),hT x i ((le_max_right _ _).trans hx)]
  smul_mem':=by
    intro c f hf
    obtain ⟨hfC,r,hr,hR⟩:=hf
    exact ⟨contDiff_const.smul hfC,r,hr,fun x i hx=>by simp [hR x i hx]⟩

lemma london_many_core_contDiff (ℓ:S→ℝ)(f:londonManyCore ℓ (E:=E)):
    ContDiff ℝ 1 (f:((S→E)→ℝ)):=f.2.1
lemma london_many_core_compact (ℓ:S→ℝ)(f:londonManyCore ℓ (E:=E)):
    HasCompactSupport (f:((S→E)→ℝ)):=by
  obtain ⟨r,hr,hS⟩:=f.2.2
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi (fun i:S=>isCompact_closedBall (0:E) (r i)))
  intro x hx
  rw [mem_univ_pi]
  intro i
  rw [mem_closedBall,dist_zero_right]
  by_contra h
  exact hx (hS x i (le_of_not_ge h))

def londonManyProductGenerators (ℓ:S→ℝ):Set ((S→E)→ℝ):=
  {g|∃f:S→E→ℝ,(∀i,ContDiff ℝ 1 (f i)) ∧
    (∃r:S→ℝ,(∀i,r i<ℓ i) ∧ ∀i x,r i≤‖x‖→f i x=0) ∧ g=londonManyProductWave f}

def londonManyProductCore (ℓ:S→ℝ):Submodule ℝ ((S→E)→ℝ):=Submodule.span ℝ (londonManyProductGenerators ℓ)

lemma london_many_product_core_le (ℓ:S→ℝ):londonManyProductCore ℓ (E:=E)≤londonManyCore ℓ:=by
  apply Submodule.span_le.mpr
  intro g hg
  obtain ⟨f,hf,⟨r,hr,hR⟩,rfl⟩:=hg
  refine ⟨london_many_product_contDiff f hf,r,hr,?_⟩
  intro x i hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hR i (x i) hx)

lemma london_many_literal_graph_add (f g:(S→E)→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)
    (hF:HasCompactSupport f)(hG:HasCompactSupport g):
    londonManyLiteralGraph μ (f+g) (hf.add hg) (hF.add hG)=
      londonManyLiteralGraph μ f hf hF+londonManyLiteralGraph μ g hg hG:=by
  apply Prod.ext
  · exact MemLp.toLp_add (hf.continuous.memLp_of_hasCompactSupport hF) (hg.continuous.memLp_of_hasCompactSupport hG)
  · funext i
    have H:∀x:S→E,londonManyLiteralCov (f+g) i x=londonManyLiteralCov f i x+londonManyLiteralCov g i x:=by
      intro x
      have hD:=((hf.differentiable le_rfl x).hasFDerivAt.add (hg.differentiable le_rfl x).hasFDerivAt).fderiv
      unfold londonManyLiteralCov londonManyPartialGrad
      rw [hD,ContinuousLinearMap.add_comp,map_add,Pi.add_apply,add_smul]
      abel
    change (london_many_literal_cov_memLp μ (f+g) (hf.add hg) (hF.add hG) i).toLp _=
      (london_many_literal_cov_memLp μ f hf hF i).toLp _+(london_many_literal_cov_memLp μ g hg hG i).toLp _
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall H

lemma london_many_literal_graph_smul (a:ℝ)(f:(S→E)→ℝ)(hf:ContDiff ℝ 1 f)(hF:HasCompactSupport f):
    londonManyLiteralGraph μ (a•f) (contDiff_const.smul hf) hF.smul_left=a•londonManyLiteralGraph μ f hf hF:=by
  apply Prod.ext
  · exact MemLp.toLp_const_smul a (hf.continuous.memLp_of_hasCompactSupport hF)
  · funext i
    have H:∀x:S→E,londonManyLiteralCov (a•f) i x=a•londonManyLiteralCov f i x:=by
      intro x
      have hD:=((hf.differentiable le_rfl x).hasFDerivAt.const_smul a).fderiv
      unfold londonManyLiteralCov londonManyPartialGrad
      rw [hD,ContinuousLinearMap.smul_comp,map_smul,Pi.smul_apply,smul_add]
      exact congrArg (_+·) (smul_smul a (f x) (londonManyRadial i x)).symm
    change (london_many_literal_cov_memLp μ (a•f) (contDiff_const.smul hf) hF.smul_left i).toLp _=
      a•(london_many_literal_cov_memLp μ f hf hF i).toLp _
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall H

def londonManyCoreGraph (ℓ:S→ℝ):londonManyCore ℓ (E:=E)→ₗ[ℝ] LondonManyCovariantGraph μ S where
  toFun f:=londonManyLiteralGraph μ f (london_many_core_contDiff ℓ f) (london_many_core_compact ℓ f)
  map_add' f g:=by
    exact london_many_literal_graph_add μ (f:((S→E)→ℝ)) (g:((S→E)→ℝ)) (london_many_core_contDiff ℓ f) (london_many_core_contDiff ℓ g) (london_many_core_compact ℓ f) (london_many_core_compact ℓ g)
  map_smul' a f:=by
    simpa only [RingHom.id_apply] using london_many_literal_graph_smul μ a (f:((S→E)→ℝ)) (london_many_core_contDiff ℓ f) (london_many_core_compact ℓ f)

def londonManyDirichlet (ℓ:S→ℝ):Submodule ℝ (LondonManyCovariantGraph μ S):=
  (LinearMap.range (londonManyCoreGraph μ ℓ)).topologicalClosure

def londonManyTensorDirichletSpan (ℓ:S→ℝ):Submodule ℝ (LondonManyCovariantGraph μ S):=
  Submodule.span ℝ {g|∃f:S→LondonAtomicH1Graph μ,(∀i,f i∈londonAtomicDirichlet μ (ℓ i)) ∧ g=londonManyTensorGraph μ f}

/-- Every truly compact product generator belongs to the finite tensor
Dirichlet span via the actual sitewise physical covariant product rule. -/
lemma london_many_product_generator_graph_mem (ℓ:S→ℝ)(g:londonManyCore ℓ (E:=E))
    (hg:(g:((S→E)→ℝ))∈londonManyProductGenerators ℓ):
    londonManyCoreGraph μ ℓ g∈londonManyTensorDirichletSpan μ ℓ:=by
  obtain ⟨f,hf,⟨r,hr,hR⟩,hEq⟩:=hg
  have hF(i:S):HasCompactSupport (f i):=HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (fun x hx=>by
      rw [mem_closedBall,dist_zero_right]
      by_contra h
      exact hx (hR i x (le_of_not_ge h)))
  let U:=fun i:S=>londonAtomicLiteralGraph μ (f i) (hf i) (hF i)
  apply Submodule.subset_span
  refine ⟨U,fun i=>london_atomic_dirichlet_core_mem μ _ _ (hr i) (f i) (hf i) (hF i) (hR i),?_⟩
  rw [show londonManyCoreGraph μ ℓ g=londonManyLiteralGraph μ g (london_many_core_contDiff ℓ g) (london_many_core_compact ℓ g) from rfl]
  have HE (p q:(S→E)→ℝ)(hp:ContDiff ℝ 1 p)(hq:ContDiff ℝ 1 q)(hP:HasCompactSupport p)(hQ:HasCompactSupport q)(h:p=q):
      londonManyLiteralGraph μ p hp hP=londonManyLiteralGraph μ q hq hQ:=by subst q;rfl
  exact (HE _ _ _ _ _ _ hEq).trans (actual_london_many_literal_tensor_graph μ f hf hF)

#print axioms london_many_product_generator_graph_mem
end
end LondonLower
