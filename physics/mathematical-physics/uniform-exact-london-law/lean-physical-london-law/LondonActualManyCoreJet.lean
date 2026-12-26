import LondonActualManyCoreGraphBound
import LondonActualCompactJetConvolution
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

local instance londonManyCoreJetNAG (K:Set (S→E))[CompactSpace K]:
    NormedAddCommGroup (BoundedContinuousFunction K (LondonC1JetValue (S→E))):=inferInstance
local instance londonManyCoreJetNS (K:Set (S→E))[CompactSpace K]:
    NormedSpace ℝ (BoundedContinuousFunction K (LondonC1JetValue (S→E))):=inferInstance

def londonManyProductInclusion (ℓ:S→ℝ):londonManyProductCore ℓ (E:=E)→ₗ[ℝ]londonManyCore ℓ (E:=E):=
  Submodule.inclusion (london_many_product_core_le ℓ (E:=E))

/-- The true graph of every finite linear combination of compact C¹ site
products is a finite tensor-span vector (not merely a formal wavefunction
with separately specified derivative components). -/
theorem actual_london_many_product_core_graph_mem (ℓ:S→ℝ)(f:londonManyProductCore ℓ (E:=E)):
    londonManyCoreGraph μ ℓ (londonManyProductInclusion ℓ f)∈londonManyTensorDirichletSpan μ ℓ:=by
  let G:=londonManyCoreGraph μ ℓ
  let P:=londonManyTensorDirichletSpan μ ℓ
  let T:=londonManyProductCore ℓ (E:=E)
  have H:∀(g:((S→E)→ℝ))(hg:g∈T),G ⟨g,london_many_product_core_le ℓ hg⟩∈P:=by
    intro g hg
    apply Submodule.span_induction (s:=londonManyProductGenerators ℓ) (p:=fun h hh=>G ⟨h,london_many_product_core_le ℓ hh⟩∈P) ?_ ?_ ?_ ?_ hg
    · intro h hh
      exact london_many_product_generator_graph_mem μ ℓ ⟨h,london_many_product_core_le ℓ (Submodule.subset_span hh)⟩ hh
    · change G 0∈P
      rw [map_zero];exact P.zero_mem
    · intro x y hx hy hX hY
      change G ((⟨x,london_many_product_core_le ℓ hx⟩:londonManyCore ℓ)+(⟨y,london_many_product_core_le ℓ hy⟩:londonManyCore ℓ))∈P
      rw [map_add]
      exact P.add_mem hX hY
    · intro a x hx hX
      change G (a•(⟨x,london_many_product_core_le ℓ hx⟩:londonManyCore ℓ))∈P
      rw [map_smul]
      exact P.smul_mem _ hX
  exact H f f.2

def londonManyCoreJet (ℓ:S→ℝ)(K:Set (S→E))[CompactSpace K]:
    londonManyCore ℓ (E:=E)→ₗ[ℝ] BoundedContinuousFunction K (LondonC1JetValue (S→E)) where
  toFun f:=londonCompactJet K f (london_many_core_contDiff ℓ f)
  map_add' f g:=by
    apply BoundedContinuousFunction.ext
    intro x
    let p:((S→E)→ℝ):=f
    let q:((S→E)→ℝ):=g
    have hD:=(((london_many_core_contDiff ℓ f).differentiable le_rfl (x:S→E)).hasFDerivAt.add
      ((london_many_core_contDiff ℓ g).differentiable le_rfl (x:S→E)).hasFDerivAt).fderiv
    change ((p+q) x,fderiv ℝ (p+q) x)=(p x,fderiv ℝ p x)+(q x,fderiv ℝ q x)
    rw [hD]
    rfl
  map_smul' a f:=by
    apply BoundedContinuousFunction.ext
    intro x
    let p:((S→E)→ℝ):=f
    have hD:=(((london_many_core_contDiff ℓ f).differentiable le_rfl (x:S→E)).hasFDerivAt.const_smul a).fderiv
    change ((a•p) x,fderiv ℝ (a•p) x)=a•(p x,fderiv ℝ p x)
    rw [hD]
    rfl

def londonManyProductJet (ℓ:S→ℝ)(K:Set (S→E))[CompactSpace K]:
    londonManyProductCore ℓ (E:=E)→ₗ[ℝ] BoundedContinuousFunction K (LondonC1JetValue (S→E)):=
  (londonManyCoreJet ℓ K).comp (londonManyProductInclusion ℓ)

/-- Uniform distance between physical C¹ jets controls the actual L²
covariant graph distance. This converts compact-domain uniform
approximation into the physical Dirichlet graph topology. -/
theorem actual_london_many_graph_jet_distance (ℓ:S→ℝ)(f g:londonManyCore ℓ (E:=E))
    [CompactSpace (londonManyBox ℓ (E:=E))]:
    ‖londonManyCoreGraph μ ℓ f-londonManyCoreGraph μ ℓ g‖≤
      2*‖londonManyCoreJet ℓ (londonManyBox ℓ) f-londonManyCoreJet ℓ (londonManyBox ℓ) g‖*londonManyBoxMass μ ℓ:=by
  let K:=londonManyBox ℓ (E:=E)
  let J:=londonManyCoreJet ℓ K
  let h:=f-g
  have hB:∀x∈K,‖(h:((S→E)→ℝ)) x‖≤‖J h‖ ∧ ‖fderiv ℝ (h:((S→E)→ℝ)) x‖≤‖J h‖:=by
    intro x hx
    have H:‖J h ⟨x,hx⟩‖≤‖J h‖:=(J h).norm_coe_le_norm _
    change ‖((h:((S→E)→ℝ)) x,fderiv ℝ (h:((S→E)→ℝ)) x)‖≤_ at H
    exact ⟨(norm_fst_le _).trans H,(norm_snd_le _).trans H⟩
  have H:=actual_london_many_core_graph_jet_bound μ ℓ h (norm_nonneg (J h)) hB
  unfold h at H
  rw [map_sub,map_sub] at H
  exact H

#print axioms actual_london_many_product_core_graph_mem
#print axioms actual_london_many_graph_jet_distance
end
end LondonLower
