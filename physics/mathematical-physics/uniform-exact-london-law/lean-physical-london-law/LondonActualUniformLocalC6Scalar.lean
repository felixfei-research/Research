import LondonActualUniformOrientationSource
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

/-- Uniform convergence of actual local physical C6 response scalar,
for both independent Dirichlet radii, all unit orientations and
arbitrary vanishing bounded perturbations and L² source differences.
The target is the canonical full hydrogen Friedrichs coefficient. -/
theorem actual_london_uniform_local_C6_response (ε:ℝ)(hε:0<ε):
    ∃s η:ℝ,0<s ∧ 0<η ∧ ∀L R:ℝ,s≤L→s≤R→∀e:E,∀he:‖e‖=1,
      ∀W:E×E→ℝ,Measurable W→∀δ:ℝ,0≤δ→δ≤η→(∀p:E×E,|W p|≤δ)→
      ∀y':Lp ℝ 2 (μ.prod μ),‖y'-londonC6SourceLp μ hDim e he‖≤η→
      let V:=londonOddDirichletSubspace μ hDim b L R
      let J:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
      ∃x:LondonOddH μ hDim b,x∈V ∧
        (∀v:LondonOddH μ hDim b,v∈V→⟪x,v⟫_ℝ-(∫p:E×E,W p*(J x) p*(J v) p ∂μ.prod μ)=⟪y',J v⟫_ℝ) ∧
        |⟪y',J x⟫_ℝ-londonActualCanonicalC6 μ hDim b e he|<ε:=by
  let ρ:=min (1/16:ℝ) (ε/256)
  have hρ:0<ρ:=lt_min (by norm_num) (by positivity)
  have hρ1:ρ≤1/16:=min_le_left _ _
  have hρE:ρ≤ε/256:=min_le_right _ _
  let η:=ρ/1024
  have hη:0<η:=by unfold η;positivity
  obtain ⟨s,hs,hProj⟩:=actual_london_uniform_orientation_projection μ hDim b ρ hρ
  refine ⟨s,η,hs,hη,?_⟩
  intro L R hL hR e he W hWM δ hδ hδη hB y' hY V J
  let y:=londonC6SourceLp μ hDim e he
  let F:=londonOddFriedrichsFormInverseCLM μ hDim b
  let P:=londonOddDirichletProjectionCLM μ hDim b L R
  let u:=F y
  let p:=P (F y')
  let p0:=P u
  have hy:‖y‖≤12:=by
    have H:=london_l2_c6_source_norm_sq μ hDim e he
    have HH:(∫q:E×E,(londonC6Source μ e q)^2 ∂μ.prod μ)≤144:=(actual_london_c6_physical_source μ hDim e he).2.2.1
    change ‖y‖^2=(∫q:E×E,(londonC6Source μ e q)^2 ∂μ.prod μ) at H
    nlinarith only [H,HH,norm_nonneg y]
  have hη1:η≤ρ:=by unfold η;linarith only [hρ]
  have hδ1:δ<1/4:=by linarith only [hδη,hη1,hρ1]
  obtain ⟨x,hx,hW,hUnique,hDist⟩:=actual_london_odd_dirichlet_perturbed_inverse μ hDim b L R W hWM hδ hδ1 hB y'
  change ‖x-p‖≤(4*δ)*‖p‖/(1-4*δ) at hDist
  have hProj0:‖p0-u‖<ρ:=hProj L R hL hR e he
  have hY':‖y'‖≤13:=by
    have H:‖y'‖≤‖y'-y‖+‖y‖:=by nth_rw 1 [show y'=y'-y+y by abel];exact norm_add_le _ _
    linarith only [H,hY,hy,hη1,hρ1]
  have hP:‖p‖≤26:=(london_odd_projection_contract μ hDim b L R (F y')).trans
    ((london_odd_actual_form_inverse_bound μ hDim b y').trans (by linarith only [hY']))
  have hPY:‖p-p0‖≤2*η:=by
    have H:p-p0=P (F (y'-y)):=by unfold p p0 u;rw [map_sub,map_sub]
    rw [H]
    exact (london_odd_projection_contract μ hDim b L R (F (y'-y))).trans
      ((london_odd_actual_form_inverse_bound μ hDim b (y'-y)).trans (mul_le_mul_of_nonneg_left hY (by norm_num)))
  have hDx:‖x-p‖≤ρ:=by
    have hDen:1/2≤1-4*δ:=by linarith only [hδη,hη1,hρ1]
    have H1:(4*δ)*‖p‖/(1-4*δ)≤(4*δ)*‖p‖/(1/2:ℝ):=div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen
    have H2:=mul_le_mul_of_nonneg_left hP (show 0≤8*δ by positivity)
    have H3:208*δ≤ρ:=by unfold η at hδη;linarith only [hδη,hρ]
    exact hDist.trans (H1.trans (by linarith only [H2,H3]))
  have hX:‖x-u‖<4*ρ:=by
    have H:‖x-u‖≤‖x-p‖+(‖p-p0‖+‖p0-u‖):=by
      rw [show x-u=(x-p)+((p-p0)+(p0-u)) by abel]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith only [H,hDx,hPY,hProj0,hη1]
  have hJ:‖J x-J u‖<8*ρ:=by
    rw [←map_sub]
    exact (london_odd_actual_embedding_bound μ hDim b (x-u)).trans_lt (by linarith only [hX])
  have hJu:‖J u‖≤48:=(london_odd_actual_embedding_bound μ hDim b u).trans (by
    have H:=london_odd_actual_form_inverse_bound μ hDim b y
    change ‖u‖≤2*‖y‖ at H
    linarith only [H,hy])
  have hJx:‖J x‖≤49:=by
    have H:‖J x‖≤‖J x-J u‖+‖J u‖:=by nth_rw 1 [show J x=J x-J u+J u by abel];exact norm_add_le _ _
    linarith only [H,hJ,hJu,hρ1]
  refine ⟨x,hx,?_,?_⟩
  · intro v hv
    have H:=hW v hv
    rw [london_odd_bounded_multiplier_pairing μ W hWM hδ hB] at H
    exact H
  · have hCanon:londonActualCanonicalC6 μ hDim b e he=⟪y,J u⟫_ℝ:=(actual_london_canonical_C6_friedrichs_inverse μ hDim b e he).2.2
    rw [hCanon,show ⟪y',J x⟫_ℝ-⟪y,J u⟫_ℝ=⟪y'-y,J x⟫_ℝ+⟪y,J x-J u⟫_ℝ by rw [inner_sub_left,inner_sub_right];ring]
    have H:=abs_add_le ⟪y'-y,J x⟫_ℝ ⟪y,J x-J u⟫_ℝ
    have H1:=abs_real_inner_le_norm (y'-y) (J x)
    have H2:=abs_real_inner_le_norm y (J x-J u)
    have h1:=mul_le_mul hY hJx (norm_nonneg _) hη.le
    have h2:=mul_le_mul hy hJ.le (norm_nonneg _) (show 0≤(12:ℝ) by norm_num)
    linarith only [H,H1,H2,h1,h2,hη1,hρE,hε]

#print axioms actual_london_uniform_local_C6_response
end
end LondonLower
