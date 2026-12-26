import LondonActualOddPerturbedInverse
import LondonActualOddDirichletSupport
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

lemma london_odd_bounded_multiplier_pairing (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)
    (hB:∀p:E×E,|W p|≤δ)(u v:Lp ℝ 2 (μ.prod μ)):
    ⟪londonBoundedScalarCLM (μ.prod μ) W hW hδ hB u,v⟫_ℝ=
      ∫p:E×E,W p*u p*v p ∂μ.prod μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(london_bounded_scalar_multiplier_memLp (μ.prod μ) W hW hδ hB u).coeFn_toLp] with p hp
  change inner ℝ ((london_bounded_scalar_multiplier_memLp (μ.prod μ) W hW hδ hB u).toLp _ p) (v p)=_
  rw [hp]
  simp [smul_eq_mul,mul_comm]

/-- Strong physical inverse convergence with simultaneous zero-extended
Dirichlet domains, arbitrary small bounded shell/energy perturbations,
and genuinely varying L² dipole source. The equation is literally the
physical Coulomb energy pairing minus the measured W multiplier. -/
theorem actual_london_odd_dirichlet_perturbed_convergence (y:Lp ℝ 2 (μ.prod μ)):
    let u:=londonOddFriedrichsFormInverse μ hDim b y
    ∀ε:ℝ,0<ε→∃s η:ℝ,0<s ∧ 0<η ∧ ∀L R:ℝ,s≤L→s≤R→
      ∀W:E×E→ℝ,Measurable W→∀δ:ℝ,0≤δ→δ≤η→(∀p:E×E,|W p|≤δ)→
      ∀y':Lp ℝ 2 (μ.prod μ),‖y'-y‖≤η→
      let V:=londonOddDirichletSubspace μ hDim b L R
      let J:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
      ∃x:LondonOddH μ hDim b,x∈V ∧
        (∀v:LondonOddH μ hDim b,v∈V→⟪x,v⟫_ℝ-(∫p:E×E,W p*(J x) p*(J v) p ∂μ.prod μ)=⟪y',J v⟫_ℝ) ∧
        ‖x-u‖<ε ∧ ‖J x-J u‖<ε:=by
  intro u ε hε
  obtain ⟨s,hs,hS⟩:=(actual_london_odd_dirichlet_unperturbed_inverse μ hDim b y).2 (ε/8) (by positivity)
  let η:=min (1/16:ℝ) (ε/(128*(‖y‖+2)))
  have hη:0<η:=lt_min (by norm_num) (by positivity)
  have hη1:η≤1/16:=min_le_left _ _
  have hη2:η≤ε/(128*(‖y‖+2)):=min_le_right _ _
  refine ⟨s,η,hs,hη,?_⟩
  intro L R hL hR W hW δ hδ hδη hB y' hy' V J
  let F:=londonOddFriedrichsFormInverseCLM μ hDim b
  let P:=londonOddDirichletProjectionCLM μ hDim b L R
  let p:=P (F y')
  let p0:=P (F y)
  have hδ1:δ<1/4:=by linarith only [hδη,hη1]
  obtain ⟨x,hx,hWk,hU,hDist⟩:=actual_london_odd_dirichlet_perturbed_inverse μ hDim b L R W hW hδ hδ1 hB y'
  change ‖x-p‖≤(4*δ)*‖p‖/(1-4*δ) at hDist
  have hP0:‖p0-u‖<ε/8:=(hS L R hL hR).1
  have hPY:‖p-p0‖≤2*η:=by
    have H: p-p0=P (F (y'-y)):=by unfold p p0;rw [map_sub,map_sub]
    rw [H]
    have h1:=london_odd_projection_contract μ hDim b L R (F (y'-y))
    have h2:=london_odd_actual_form_inverse_bound μ hDim b (y'-y)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hy' (by norm_num)))
  have hY:‖y'‖≤‖y‖+1:=by
    have H:‖y'‖≤‖y'-y‖+‖y‖:=by nth_rw 1 [show y'=y'-y+y by abel];exact norm_add_le _ _
    linarith only [H,hy',hη1]
  have hP:‖p‖≤2*(‖y‖+1):=
    (london_odd_projection_contract μ hDim b L R (F y')).trans
    ((london_odd_actual_form_inverse_bound μ hDim b y').trans (mul_le_mul_of_nonneg_left hY (by norm_num)))
  have hD:‖x-p‖≤16*η*(‖y‖+1):=by
    have H:0<1-4*δ:=by linarith
    have hD1:1/2≤1-4*δ:=by linarith only [hη1,hδη]
    have H1:(4*δ)*‖p‖/(1-4*δ)≤(4*δ)*‖p‖/(1/2:ℝ):=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hD1
    have H2:=mul_le_mul_of_nonneg_left hP (show 0≤8*δ by positivity)
    have H3:=mul_le_mul_of_nonneg_right hδη (show 0≤16*(‖y‖+1) by positivity)
    exact hDist.trans (H1.trans (by nlinarith only [H2,H3]))
  have hDX:‖x-u‖<ε/2:=by
    have H:‖x-u‖≤‖x-p‖+(‖p-p0‖+‖p0-u‖):=by
      rw [show x-u=(x-p)+((p-p0)+(p0-u)) by abel]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have Hη:η*(128*(‖y‖+2))≤ε:=(le_div_iff₀ (by positivity)).1 hη2
    have Ha:0≤η*‖y‖:=by positivity
    nlinarith only [H,hD,hPY,hP0,Hη,Ha,hη.le]
  refine ⟨x,hx,?_,hDX.trans (by linarith),?_⟩
  · intro v hv
    have H:=hWk v hv
    rw [london_odd_bounded_multiplier_pairing μ W hW hδ hB] at H
    exact H
  · rw [←map_sub]
    have H:=london_odd_actual_embedding_bound μ hDim b (x-u)
    linarith only [H,hDX]

#print axioms actual_london_odd_dirichlet_perturbed_convergence
end
end LondonLower
