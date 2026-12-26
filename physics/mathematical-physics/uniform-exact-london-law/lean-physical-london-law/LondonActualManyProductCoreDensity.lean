import LondonActualManyCoreJet
import LondonActualJetApproxIdentity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

local instance londonManyJetNAG (K:Set (S→E))[CompactSpace K]:
    NormedAddCommGroup (BoundedContinuousFunction K (LondonC1JetValue (S→E))):=inferInstance
local instance londonManyJetNS (K:Set (S→E))[CompactSpace K]:
    NormedSpace ℝ (BoundedContinuousFunction K (LondonC1JetValue (S→E))):=inferInstance

include μ

/-- Compact C¹ product-core approximation of an arbitrary genuinely
localized C¹ configuration-space wave.  The approximation is obtained
by the actual product Haar approximate identity; each translate stays
strictly within the local site balls. -/
theorem actual_london_many_product_core_jet_dense (ℓ:S→ℝ)(f:londonManyCore ℓ (E:=E))
    [CompactSpace (londonManyBox ℓ (E:=E))]{ε:ℝ}(hε:0<ε):
    ∃p:londonManyProductCore ℓ (E:=E),
      ‖londonManyCoreJet ℓ (londonManyBox ℓ) f-londonManyProductJet ℓ (londonManyBox ℓ) p‖<ε:=by
  let K:=londonManyBox ℓ (E:=E)
  let ν:=londonManyMeasure μ S
  let F:= (f:((S→E)→ℝ))
  have hF:ContDiff ℝ 1 F:=london_many_core_contDiff ℓ f
  have hFC:HasCompactSupport F:=london_many_core_compact ℓ f
  obtain ⟨r₀,hr₀,hR₀⟩:=f.2.2
  obtain ⟨δ,hδ,hNear⟩:=actual_london_uniform_jet_approx_identity ν F hF hFC (ε:=ε/3) (by positivity)
  let a:Option S→ℝ:=fun k=>k.elim δ (fun i=>ℓ i-r₀ i)
  let m:ℝ:=Finset.univ.inf' Finset.univ_nonempty a
  have hm:0<m:=by
    unfold m
    rw [Finset.lt_inf'_iff]
    intro k _
    cases k with
    | none=>exact hδ
    | some i=>exact sub_pos.mpr (hr₀ i)
  let r:=m/4
  have hr:0<r:=by positivity
  have hδr:2*r≤δ:=by
    have H:m≤a none:=Finset.inf'_le _ (Finset.mem_univ none)
    change m≤δ at H
    unfold r
    linarith only [H,hm]
  have hri(i:S):r₀ i+r<ℓ i:=by
    have H:m≤a (some i):=Finset.inf'_le _ (Finset.mem_univ (some i))
    change m≤ℓ i-r₀ i at H
    unfold r
    linarith only [H,hm]
  obtain ⟨ψ,hψ,hψS,hψR,hφ,hΦ,hφP,hφM,hφR⟩:=actual_london_many_product_mollifier (S:=S) μ hr
  let φ:=londonManyProductWave (fun _:S=>ψ)
  let g:=F ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] φ
  have hg:ContDiff ℝ 1 g:=hΦ.contDiff_convolution_right _ (hF.continuous.integrable_of_hasCompactSupport hFC : Integrable F ν).locallyIntegrable hφ
  let Y:=londonCompactJet K g hg
  let J:=londonManyCoreJet ℓ K
  let P:=londonManyProductJet ℓ K
  have hNeg:MeasurePreserving (fun x:S→E=>-x) ν ν:=measurePreserving_pi (fun _:S=>μ) (fun _:S=>μ) (fun _=>Measure.measurePreserving_neg μ)
  letI:IsNegInvariant ν:=⟨hNeg.map_eq⟩
  have hComm:(φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] F)=g:=by
    have H:(ContinuousLinearMap.mul ℝ ℝ).flip=ContinuousLinearMap.mul ℝ ℝ:=by ext;exact mul_comm _ _
    simpa only [H] using (convolution_flip (L:=ContinuousLinearMap.mul ℝ ℝ) (μ:=ν) (f:=F) (g:=φ))
  have hClose:‖J f-Y‖≤ε/3:=by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    change ‖londonC1Jet F (x:S→E)-londonC1Jet g (x:S→E)‖≤ε/3
    rw [norm_sub_rev,←hComm]
    exact hNear φ hφ hΦ hφP hφM (fun y hy=>hφR y (hδr.trans hy)) x
  let T:=Submodule.span ℝ {j:BoundedContinuousFunction K (LondonC1JetValue (S→E))|
    ∃y:S→E,F y≠0 ∧ j=londonCompactJet K (fun x=>φ (x-y)) (london_translated_contDiff φ hφ y)}
  have hY:Y∈T.topologicalClosure:=actual_london_compact_jet_convolution_span ν K F φ hF hφ hFC hΦ
  have hT:T≤LinearMap.range P:=by
    apply Submodule.span_le.mpr
    intro j hj
    obtain ⟨y,hy,rfl⟩:=hj
    let q:=fun x:S→E=>φ (x-y)
    have hGen:q∈londonManyProductGenerators ℓ:=by
      refine ⟨fun i x=>ψ (x-y i),fun i=>london_translated_contDiff ψ hψ (y i),
        ⟨fun i=>r₀ i+r,hri,?_⟩,rfl⟩
      intro i x hx
      have hYnorm:‖y i‖<r₀ i:=lt_of_not_ge (fun h=>hy (hR₀ y i h))
      have H:‖x‖≤‖x-y i‖+‖y i‖:=by
        simpa only [sub_add_cancel] using norm_add_le (x-y i) (y i)
      exact hψR _ (by linarith only [hx,hYnorm,H])
    let p:londonManyProductCore ℓ (E:=E):=⟨q,Submodule.subset_span hGen⟩
    exact ⟨p,rfl⟩
  have hY':Y∈closure (LinearMap.range P:Set (BoundedContinuousFunction K (LondonC1JetValue (S→E)))):=
    closure_mono hT hY
  obtain ⟨z,hz,hDist⟩:=Metric.mem_closure_iff.mp hY' (ε/3) (by positivity)
  obtain ⟨p,rfl⟩:=hz
  refine ⟨p,?_⟩
  have hDN:dist Y (P p)=‖Y-P p‖:=by exact dist_eq_norm Y (P p)
  have hD:‖Y-P p‖<ε/3:=hDN ▸ hDist
  calc
    ‖J f-P p‖=‖(J f-Y)+(Y-P p)‖:=by congr 1;abel
    _≤‖J f-Y‖+‖Y-P p‖:=norm_add_le _ _
    _<ε:=by linarith only [hClose,hD,hε]

/-- Every actual many-body physical Dirichlet H¹ graph belongs to the
closure of the span of genuine local Dirichlet tensor graphs. This is
the exhaustion direction needed to extend the finite neutral C6 lower
bound to the authentic many-body form domain. No density of tensors is
assumed. -/
theorem actual_london_many_dirichlet_tensor_exhaustion (ℓ:S→ℝ):
    londonManyDirichlet μ ℓ≤(londonManyTensorDirichletSpan μ ℓ).topologicalClosure:=by
  let K:=londonManyBox ℓ (E:=E)
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp (london_many_box_compact ℓ (E:=E))
  let G:=londonManyCoreGraph μ ℓ
  let T:=londonManyTensorDirichletSpan μ ℓ
  let C:=londonManyBoxMass μ ℓ
  have hC:0≤C:=norm_nonneg _
  change closure (LinearMap.range G:Set (LondonManyCovariantGraph μ S))⊆closure (T:Set _)
  apply closure_minimal _ isClosed_closure
  intro x hx
  obtain ⟨f,rfl⟩:=hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d:=ε/(2*(C+1))
  have hd:0<d:=by positivity
  obtain ⟨p,hp⟩:=actual_london_many_product_core_jet_dense μ ℓ f hd
  let g:=londonManyProductInclusion ℓ p
  refine ⟨G g,actual_london_many_product_core_graph_mem μ ℓ p,?_⟩
  have H:=actual_london_many_graph_jet_distance μ ℓ f g
  have HJ:‖londonManyCoreJet ℓ K f-londonManyCoreJet ℓ K g‖<d:=hp
  rw [dist_eq_norm]
  change ‖G f-G g‖<ε
  have Hbound:2*‖londonManyCoreJet ℓ K f-londonManyCoreJet ℓ K g‖*C≤2*d*C:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HJ.le (by norm_num)) hC
  have hε':2*d*C<ε:=by
    unfold d
    have hP:0<C+1:=by linarith only [hC]
    calc
      _=ε*C/(C+1):=by field_simp [hP.ne']
      _<ε:=(div_lt_iff₀ hP).2 (by nlinarith only [hε])
  exact H.trans_lt (Hbound.trans_lt hε')

#print axioms actual_london_many_dirichlet_tensor_exhaustion
end
end LondonLower
