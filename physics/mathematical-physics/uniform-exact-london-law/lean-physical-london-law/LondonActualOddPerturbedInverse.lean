import LondonNeumannClosedForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

lemma london_odd_actual_embedding_bound (u:LondonOddH μ hDim b):‖londonEnergyL2Embedding u‖≤2*‖u‖:=by
  have H:=actual_london_energy_hilbert_gap μ hDim b u
  nlinarith only [H,norm_nonneg (londonEnergyL2Embedding u),norm_nonneg u,mul_nonneg (norm_nonneg (londonEnergyL2Embedding u)) (norm_nonneg u)]

lemma london_odd_actual_form_inverse_bound (y:Lp ℝ 2 (μ.prod μ)):
    ‖londonOddFriedrichsFormInverse μ hDim b y‖≤2*‖y‖:=by
  let u:=londonOddFriedrichsFormInverse μ hDim b y
  have H:=london_odd_friedrichs_inverse_identity μ hDim b y u
  rw [real_inner_self_eq_norm_sq] at H
  have H0:=real_inner_le_norm y (londonEnergyL2Embedding u)
  have H1:=mul_le_mul_of_nonneg_left (london_odd_actual_embedding_bound μ hDim b u) (norm_nonneg y)
  have HH:‖u‖^2≤2*‖y‖*‖u‖:=by change ‖u‖^2=⟪y,londonEnergyL2Embedding u⟫_ℝ at H; nlinarith only [H,H0,H1]
  by_contra hn
  have hn':2*‖y‖<‖u‖:=lt_of_not_ge hn
  have hp:0<‖u‖:=lt_of_le_of_lt (by positivity) hn'
  nlinarith only [HH,mul_pos (sub_pos.mpr hn') hp]

def londonOddFriedrichsFormInverseLinear: Lp ℝ 2 (μ.prod μ)→ₗ[ℝ] LondonOddH μ hDim b where
  toFun:=londonOddFriedrichsFormInverse μ hDim b
  map_add':=by
    intro y z
    let F:=londonOddFriedrichsFormInverse μ hDim b
    let d:=F (y+z)-(F y+F z)
    have HH:⟪d,d⟫_ℝ=0:=by
      unfold d
      rw [inner_sub_left,inner_add_left,london_odd_friedrichs_inverse_identity,london_odd_friedrichs_inverse_identity,london_odd_friedrichs_inverse_identity,inner_add_left]
      ring
    rw [real_inner_self_eq_norm_sq] at HH
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero HH))
  map_smul':=by
    intro a y
    let F:=londonOddFriedrichsFormInverse μ hDim b
    let d:=F (a•y)-a•F y
    have HH:⟪d,d⟫_ℝ=0:=by
      unfold d
      rw [inner_sub_left,real_inner_smul_left,london_odd_friedrichs_inverse_identity,london_odd_friedrichs_inverse_identity,real_inner_smul_left]
      ring
    rw [real_inner_self_eq_norm_sq] at HH
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero HH))

def londonOddFriedrichsFormInverseCLM:Lp ℝ 2 (μ.prod μ)→L[ℝ] LondonOddH μ hDim b:=
  (londonOddFriedrichsFormInverseLinear μ hDim b).mkContinuous 2 (london_odd_actual_form_inverse_bound μ hDim b)

def londonOddDirichletProjectionCLM (L R:ℝ):LondonOddH μ hDim b→L[ℝ] LondonOddH μ hDim b:=
  let V:=londonOddDirichletSubspace μ hDim b L R
  letI:CompleteSpace V:=(london_odd_dirichlet_closed μ hDim b L R).completeSpace_coe
  V.starProjection

lemma london_odd_projection_contract (L R:ℝ)(u:LondonOddH μ hDim b):
    ‖londonOddDirichletProjectionCLM μ hDim b L R u‖≤‖u‖:=by
  let p:=londonOddDirichletProjection μ hDim b L R u
  have H:=actual_london_odd_dirichlet_projection μ hDim b L R u
  have hOrth:⟪u-p,p⟫_ℝ=0:=(H.2 p H.1).1
  have hEq:‖u‖^2=‖u-p‖^2+‖p‖^2:=by
    conv_lhs=>rw [show u=(u-p)+p by abel,norm_add_sq_real,hOrth,mul_zero,add_zero]
  change ‖p‖≤‖u‖
  nlinarith only [hEq,sq_nonneg ‖u-p‖,norm_nonneg p,norm_nonneg u]

/-- Physical shifted local pair weak inverse, including arbitrary bounded
signed perturbations. This is the lower manuscript's W_left+W_right+
e_left+e_right, not an abstract independent spectral scalar. -/
theorem actual_london_odd_dirichlet_perturbed_inverse (L R:ℝ)
    (W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hSmall:δ<1/4)(hB:∀p:E×E,|W p|≤δ)
    (y:Lp ℝ 2 (μ.prod μ)):
    let V:=londonOddDirichletSubspace μ hDim b L R
    let J:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
    let M:=londonBoundedScalarCLM (μ.prod μ) W hW hδ hB
    let p:=londonOddDirichletProjection μ hDim b L R (londonOddFriedrichsFormInverse μ hDim b y)
    ∃x:LondonOddH μ hDim b,x∈V ∧
      (∀v:LondonOddH μ hDim b,v∈V→⟪x,v⟫_ℝ-⟪M (J x),J v⟫_ℝ=⟪y,J v⟫_ℝ) ∧
      (∀z:LondonOddH μ hDim b,z∈V→(∀v:LondonOddH μ hDim b,v∈V→⟪z,v⟫_ℝ-⟪M (J z),J v⟫_ℝ=⟪y,J v⟫_ℝ)→z=x) ∧
      ‖x-p‖≤(4*δ)*‖p‖/(1-4*δ):=by
  intro V J M p
  let F:=londonOddFriedrichsFormInverseCLM μ hDim b
  let P:=londonOddDirichletProjectionCLM μ hDim b L R
  let K:=P.comp (F.comp (M.comp J))
  have hProj(z:LondonOddH μ hDim b):P z∈V:=(actual_london_odd_dirichlet_projection μ hDim b L R z).1
  have hBound(z:LondonOddH μ hDim b):‖K z‖≤(4*δ)*‖z‖:=by
    have hJ:=london_odd_actual_embedding_bound μ hDim b z
    have hM:=london_bounded_scalar_l2_norm (μ.prod μ) W hW hδ hB (J z)
    have hF:=london_odd_actual_form_inverse_bound μ hDim b (M (J z))
    have hP:=london_odd_projection_contract μ hDim b L R (F (M (J z)))
    change ‖P (F (M (J z)))‖≤_
    calc
      _≤‖F (M (J z))‖:=hP
      _≤2*‖M (J z)‖:=hF
      _≤2*(δ*‖J z‖):=mul_le_mul_of_nonneg_left hM (by norm_num)
      _≤2*(δ*(2*‖z‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hδ) (by norm_num)
      _=_:=by ring
  obtain ⟨x,hx,hX,hU,hN,hD⟩:=london_neumann_closed_form V (london_odd_dirichlet_closed μ hDim b L R) K
      (show 0≤4*δ by positivity) (by linarith) hBound (fun z=>hProj _) p (hProj _)
  have hPV(s:LondonOddH μ hDim b)(v:LondonOddH μ hDim b)(hv:v∈V):⟪P s,v⟫_ℝ=⟪s,v⟫_ℝ:=by
    have H:⟪s-P s,v⟫_ℝ=0:=(actual_london_odd_dirichlet_projection μ hDim b L R s).2 v hv |>.1
    rw [inner_sub_left] at H
    linarith only [H]
  have hPair(z v:LondonOddH μ hDim b)(hv:v∈V):⟪K z,v⟫_ℝ=⟪M (J z),J v⟫_ℝ:=by
    change ⟪P (F (M (J z))),v⟫_ℝ=_
    rw [hPV _ v hv]
    exact london_odd_friedrichs_inverse_identity μ hDim b _ _
  have hpPair(v:LondonOddH μ hDim b)(hv:v∈V):⟪p,v⟫_ℝ=⟪y,J v⟫_ℝ:=by
    change ⟪P (F y),v⟫_ℝ=_
    rw [hPV _ v hv]
    exact london_odd_friedrichs_inverse_identity μ hDim b _ _
  refine ⟨x,hx,?_,?_,hD⟩
  · intro v hv
    have H:⟪x,v⟫_ℝ=⟪p+K x,v⟫_ℝ:=congrArg (fun z:LondonOddH μ hDim b=>⟪z,v⟫_ℝ) hX
    rw [inner_add_left,hpPair v hv,hPair x v hv] at H
    linarith only [H]
  · intro z hz hZ
    have hDmem:z-(p+K z)∈V:=V.sub_mem hz (V.add_mem (hProj _) (hProj _))
    have HH:⟪z-(p+K z),z-(p+K z)⟫_ℝ=0:=by
      rw [inner_sub_left,inner_add_left,hpPair _ hDmem,hPair z _ hDmem]
      have hS:=hZ _ hDmem
      linarith only [hS]
    rw [real_inner_self_eq_norm_sq] at HH
    exact hU z (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero HH)))

#print axioms london_odd_actual_form_inverse_bound
#print axioms actual_london_odd_dirichlet_perturbed_inverse
end
end LondonLower
