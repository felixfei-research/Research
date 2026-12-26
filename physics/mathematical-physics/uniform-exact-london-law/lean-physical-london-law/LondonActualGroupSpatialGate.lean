import LondonActualFermionWeakH1
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {P:Type*} [Fintype P] [DecidableEq P] {I:Type*} [Fintype I]

lemma london_admissible_sum (b:I→E)(F:P→(S→E)→ℝ)(c:P→ℝ)
    (hF:∀p,londonGroupFormAdmissible μ b (F p))
    (hD:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀p i j,DifferentiableAt ℝ (fun t:ℝ=>F p (londonSiteLine x i (b j) t)) 0):
    londonGroupFormAdmissible μ b (fun x=>∑p,c p*F p x):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let W:=fun x:S→E=>∑p,c p*F p x
  have hW:MemLp W 2 ν:=memLp_finset_sum Finset.univ (fun p _=>((hF p).1.const_mul (c p)))
  refine ⟨hW,?_,?_⟩
  · intro i j
    have he:(fun x=>londonSiteSlope W x i (b j))=ᶠ[ae ν]fun x=>∑p,c p*londonSiteSlope (F p) x i (b j):=by
      filter_upwards [hD] with x hx
      exact london_site_slope_finset_sum F c x i (b j) (fun p=>hx p i j)
    exact (memLp_congr_ae he).2 (memLp_finset_sum Finset.univ (fun p _=>((hF p).2.1 i j).const_mul (c p)))
  · intro i
    let V:=fun x:S→E=>|1-2*‖x i‖⁻¹|
    let C:=∑p:P,(c p)^2
    have hV:Measurable V:=by unfold V;measurability
    have hI:Integrable (fun x:S→E=>C*(∑p:P,V x*(F p x)^2)) ν:=
      (integrable_finset_sum Finset.univ (fun p _=>(hF p).2.2 i)).const_mul _
    apply hI.mono' (hV.aestronglyMeasurable.mul hW.integrable_sq.1)
    apply Eventually.of_forall
    intro x
    change ‖V x*(W x)^2‖≤C*(∑p:P,V x*(F p x)^2)
    rw [Real.norm_of_nonneg (by unfold V;positivity :0≤V x*(W x)^2)]
    have H:W x^2≤C*(∑p:P,(F p x)^2):=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun p=>F p x)
    have H2:=mul_le_mul_of_nonneg_left H (abs_nonneg (1-2*‖x i‖⁻¹))
    change V x*(W x)^2≤V x*(C*∑p:P,(F p x)^2) at H2
    rw [←Finset.mul_sum]
    exact H2.trans_eq (by ring)

/-- All actual normalized spatial-group gate inputs for the physical
fermionic embedding, collected in one kernel theorem: real H¹ form
admissibility including nuclear integrability, compact-site support,
global bounded Lipschitz, actual a.e. line derivatives, and exact
normalization. No regularity of the assembled trial is assumed. -/
theorem actual_london_correlated_spatial_gate
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0){J:ℝ}(hJ:0≤J)(hJd:∀t,|χ' t|≤J)
    (s:S→ℝ)(hs:∀i,0<s i)
    (ψ:P→E→E→ℝ)(hψ:∀p,ContDiff ℝ 1 (fun z:E×E=>ψ p z.1 z.2))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hRt:∀p x z,ψ p x (-z)= -ψ p x z)
    (L:ℝ)(hLp:0≤L)(hLs:∀i,L≤s i/10)
    (hSuppL:∀p x z,L≤‖x‖→ψ p x z=0)(hSuppR:∀p x z,L≤‖z‖→ψ p x z=0)
    (a d:P→S)(hpair:∀p,a p≠d p)(hDistinct:∀p q,p≠q→({a p,d p}:Finset S)≠{a q,d q})
    (r:S→S→ℝ):
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (s i)
    let W:=londonCorrelatedGroupTrial μ φ ψ a d r
    londonGroupFormAdmissible μ b W ∧ londonBoundedLip W ∧
    (∀x i,s i/10≤‖x i‖→W x=0) ∧
    (∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i:S,∀j:I,DifferentiableAt ℝ
      (fun t:ℝ=>W (londonSiteLine x i (b j) t)) 0) ∧
    (∫x:S→E,(W x)^2 ∂Measure.pi (fun _:S=>μ))=1:=by
  intro φ W
  let ν:=Measure.pi (fun _:S=>μ)
  let F:=londonGroupComponent φ ψ a d
  let c:=fun p:Option P=>(Real.sqrt (1+londonGroupPairBudget μ ψ a d r))⁻¹*
    p.elim (1:ℝ) (fun p=>-((r (a p) (d p))^3)⁻¹)
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  have hDom:=fun i:S=>actual_london_cutoff_atomic_form_domain μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out (hs i)
  have hCut:=fun i:S=>actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)
  have hψDom:=fun p:P=>actual_london_smooth_compact_pair_form_domain μ hDim (ψ p) (hψ p) hLp (hSuppL p) (hSuppR p) b
  have hψSlM:=fun p:P=>fun j:I=>london_pair_smooth_slopes_continuous (ψ p) (hψ p) (b j)
  have hφ:∀i,MemLp (φ i) 2 μ:=fun i=>(hDom i).1
  have hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1:=fun i=>(hCut i).2.1.2
  have he:∀i x,φ i (-x)=φ i x:=fun i x=>(hCut i).2.2.1 _ _ (norm_neg _)
  have hGround:=actual_london_ground_group_form_admissible μ b φ hφ (fun i=>(hDom i).2.2.1) (fun i=>(hDom i).2.2.2.1)
  have hPair:=fun p:P=>actual_london_pair_group_form_admissible μ b φ hφ (fun i=>(hDom i).2.2.1) (fun i=>(hDom i).2.2.2.1)
    (ψ p) (hψDom p).1 (hψ p).continuous.measurable
    (fun j=>((hψDom p).2.1 j).1) (fun j=>((hψDom p).2.1 j).2)
    (fun j=>(hψSlM p j).1.measurable) (fun j=>(hψSlM p j).2.measurable)
    (hψDom p).2.2.1 (hψDom p).2.2.2.1 (a p) (d p) (hpair p)
  have hComp:∀p:Option P,londonGroupFormAdmissible μ b (F p):=by
    intro p;cases p with
    | none=>exact hGround
    | some p=>exact hPair p
  have hAtomAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff];simpa using (measure_singleton (μ:=μ) (0:E))
  have hAE:∀ᵐx:S→E ∂ν,∀i:S,x i≠0:=by
    rw [ae_all_iff]
    intro i;exact (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae hAtomAE
  have hDiff:∀ᵐx:S→E ∂ν,∀(p:Option P) i j,DifferentiableAt ℝ
       (fun t:ℝ=>F p (londonSiteLine x i (b j) t)) 0:=by
    filter_upwards [hAE] with x hx
    intro p i j
    cases p with
    | none => exact london_ground_group_line_differentiable φ x i (b j) ((hDom i).2.1 (x i) (hx i))
    | some p => exact london_pair_group_line_differentiable φ (ψ p) ((hψ p).differentiable (by norm_num)) x (a p) (d p) i (hpair p) (b j) ((hDom i).2.1 _ (hx i))
  have hW:W=(fun x:S→E=>∑p:Option P,c p*F p x):=by
    funext x
    unfold W londonCorrelatedGroupTrial c
    simp only [mul_assoc,←Finset.mul_sum,Fintype.sum_option,F,londonGroupComponent,Option.elim_none,Option.elim_some,one_mul,neg_mul,Finset.sum_neg_distrib,londonPairExcitation,div_eq_inv_mul,sub_eq_add_neg]
  have hBLφ:∀i:S,londonBoundedLip (φ i):=by
    intro i
    have H:=actual_london_cutoff_atomic_lipschitz_compact μ hDim χ χ' hχ hD hχ0 hχ1 hχin hχout hJ hJd (hs i)
    exact londonBoundedLip.of_compact H.1 H.2
  have hBLψ:∀p:P,londonBoundedLip (fun z:E×E=>ψ p z.1 z.2):=by
    intro p
    have hc:=london_pair_smooth_compact (ψ p) L (hSuppL p) (hSuppR p)
    obtain ⟨B,hB,hBound⟩:=london_continuous_compact_bound _ (hψ p).continuous hc
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hc (hψ p) (by norm_num)
    exact ⟨⟨B,hB,hBound⟩,⟨(K:ℝ),K.2,hK.norm_sub_le⟩⟩
  refine ⟨by rw [hW];exact london_admissible_sum μ b F c hComp hDiff,
    (actual_london_correlated_group_bounded_lip μ φ hBLφ ψ hBLψ a d r).2,?_,?_,?_⟩
  · intro x i hi
    have hZero:∀p:Option P,F p x=0:=by
      intro p
      cases p with
      | none=>exact london_ground_product_outside_zero φ s (fun i=>(hCut i).2.2.2) x i hi
      | some p=>exact london_pair_product_outside_zero φ s (fun i=>(hCut i).2.2.2) (ψ p) (a p) (d p) L hLs (hSuppL p) (hSuppR p) x i hi
    simp [hW,hZero]
  · filter_upwards [hDiff] with x hx
    intro i j
    rw [hW]
    exact DifferentiableAt.fun_sum (fun p _=>(hx p i j).const_mul (c p))
  · exact (actual_london_normalized_correlated_group_trial μ φ hφ hNorm he ψ (fun p=>(hψDom p).1) hL hRt a d hpair hDistinct r).2.2.2

#print axioms actual_london_correlated_spatial_gate
end
end LondonLower
