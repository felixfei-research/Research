import LondonActualLocalSourceL2
import LondonActualOddPerturbedConvergence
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

lemma london_dipole_angular_orientation_lipschitz (e e' x z:E)(he:‖e‖=1)(he':‖e'‖=1):
    |londonDipoleAngular e x z-londonDipoleAngular e' x z|≤6*‖e-e'‖*‖x‖*‖z‖:=by
  have H1:=abs_real_inner_le_norm e x
  have H2:=abs_real_inner_le_norm e' z
  have H3:=abs_real_inner_le_norm (e-e') z
  have H4:=abs_real_inner_le_norm (e-e') x
  rw [he,one_mul] at H1
  rw [he',one_mul] at H2
  have H: londonDipoleAngular e x z-londonDipoleAngular e' x z=
      -3*(⟪e,x⟫_ℝ*⟪e-e',z⟫_ℝ+⟪e-e',x⟫_ℝ*⟪e',z⟫_ℝ):=by
    unfold londonDipoleAngular
    rw [inner_sub_left,inner_sub_left]
    ring
  rw [H,abs_mul,abs_of_nonpos (show (-3:ℝ)≤0 by norm_num),neg_neg]
  have hA:=abs_add_le (⟪e,x⟫_ℝ*⟪e-e',z⟫_ℝ) (⟪e-e',x⟫_ℝ*⟪e',z⟫_ℝ)
  simp only [abs_mul] at hA
  have hB:=mul_le_mul H1 H3 (abs_nonneg _) (norm_nonneg x)
  have hC:=mul_le_mul H4 H2 (abs_nonneg _) (by positivity)
  nlinarith only [hA,hB,hC]

/-- The actual canonical physical pair source is uniformly Lipschitz
in unit orientation, with a global L² bound from the true second
moment of the hydrogen ground orbital. -/
theorem actual_london_canonical_source_orientation_lipschitz (e e':E)(he:‖e‖=1)(he':‖e'‖=1):
    ‖londonC6SourceLp μ hDim e he-londonC6SourceLp μ hDim e' he'‖≤18*‖e-e'‖:=by
  let g:=londonHydrogenOrbital μ
  let F:=londonC6Source μ e
  let G:=londonC6Source μ e'
  have hF:MemLp F 2 (μ.prod μ):=(actual_london_c6_physical_source μ hDim e he).1
  have hG:MemLp G 2 (μ.prod μ):=(actual_london_c6_physical_source μ hDim e' he').1
  let A:=fun x:E=>‖x‖^2*(g x)^2
  have hAI:Integrable A μ:=(actual_london_hydrogen_physical_second_moment μ hDim).1
  have hAN:(∫x:E,A x ∂μ)=3:=(actual_london_hydrogen_physical_second_moment μ hDim).2
  have hPoint:∀p:E×E,(F p-G p)^2≤36*‖e-e'‖^2*(A p.1*A p.2):=by
    intro p
    have H:=london_dipole_angular_orientation_lipschitz e e' p.1 p.2 he he'
    have HH:=pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs] at HH
    have H2:=mul_le_mul_of_nonneg_right HH (mul_nonneg (sq_nonneg (g p.1)) (sq_nonneg (g p.2)))
    unfold F G londonC6Source A
    change (londonDipoleAngular e p.1 p.2*g p.1*g p.2-londonDipoleAngular e' p.1 p.2*g p.1*g p.2)^2≤_
    nlinarith only [H2]
  have hI:Integrable (fun p:E×E=>(F p-G p)^2) (μ.prod μ):=(hF.sub hG).integrable_sq
  have H:=integral_mono hI ((hAI.mul_prod hAI).const_mul (36*‖e-e'‖^2)) hPoint
  change (∫p:E×E,(F p-G p)^2 ∂μ.prod μ)≤∫p:E×E,(36*‖e-e'‖^2)*(A p.1*A p.2) ∂μ.prod μ at H
  rw [integral_const_mul,integral_prod_mul A A,hAN] at H
  have hN:‖hF.toLp F-hG.toLp G‖^2=∫p:E×E,(F p-G p)^2 ∂μ.prod μ:=by
    rw [←MemLp.toLp_sub,london_pauli_real_l2_norm_sq]
    rfl
  rw [←hN] at H
  change ‖hF.toLp F-hG.toLp G‖≤18*‖e-e'‖
  nlinarith only [H,norm_nonneg (hF.toLp F-hG.toLp G),norm_nonneg (e-e')]

/-- Uniform actual local Dirichlet energy projection convergence for
all unit orientations. Compactness is only of the three-dimensional
orientation sphere, not of the physical inverse. -/
theorem actual_london_uniform_orientation_projection (ε:ℝ)(hε:0<ε):
    ∃s:ℝ,0<s ∧ ∀L R:ℝ,s≤L→s≤R→∀e:E,∀he:‖e‖=1,
      let u:=londonOddFriedrichsFormInverse μ hDim b (londonC6SourceLp μ hDim e he)
      ‖londonOddDirichletProjection μ hDim b L R u-u‖<ε:=by
  classical
  let U:=sphere (0:E) 1
  let r:=ε/144
  have hr:0<r:=by unfold r;positivity
  have hU:IsCompact U:=isCompact_sphere _ _
  obtain ⟨t,htU,htFin,htCov⟩:=hU.elim_finite_subcover_image
    (c:=fun e:E=>ball e r) (fun _ _=>isOpen_ball) (by
      intro e he
      exact mem_iUnion₂.2 ⟨e,he,mem_ball_self hr⟩)
  let u0:=fun e:U=>londonOddFriedrichsFormInverse μ hDim b (londonC6SourceLp μ hDim e.1 (by
    have H:=e.2;simpa [U,mem_sphere,dist_zero_right] using H))
  have hExists:∀e:U,∃s:ℝ,0<s ∧ ∀L R:ℝ,s≤L→s≤R→
      ‖londonOddDirichletProjection μ hDim b L R (u0 e)-u0 e‖<ε/2:=by
    intro e
    have he:‖e.1‖=1:=by have H:=e.2;simpa [U,mem_sphere,dist_zero_right] using H
    obtain ⟨s,hs,H⟩:=(actual_london_odd_dirichlet_unperturbed_inverse μ hDim b (londonC6SourceLp μ hDim e.1 he)).2 (ε/2) (by positivity)
    exact ⟨s,hs,fun L R hL hR=>(H L R hL hR).1⟩
  choose s hs hNear using hExists
  let sa:E→ℝ:=fun e=>if h:e∈U then s ⟨e,h⟩ else 1
  let T:Finset ℝ:=insert 1 (htFin.toFinset.image sa)
  let M:=T.max' (⟨1,Finset.mem_insert_self _ _⟩)
  refine ⟨M,zero_lt_one.trans_le (Finset.le_max' T _ (Finset.mem_insert_self _ _)),?_⟩
  intro L R hL hR e he u
  have hu:e∈U:=by simpa [U,mem_sphere,dist_zero_right] using he
  obtain ⟨e',he't,hn⟩:=mem_iUnion₂.mp (htCov hu)
  have he'U:e'∈U:=htU he't
  have he':‖e'‖=1:=by simpa [U,mem_sphere,dist_zero_right] using he'U
  have heM:sa e'≤M:=Finset.le_max' T _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e',htFin.mem_toFinset.2 he't,rfl⟩))
  have heM':s ⟨e',he'U⟩≤M:=by simpa [sa,he'U] using heM
  have hp0:=hNear ⟨e',he'U⟩ L R (heM'.trans hL) (heM'.trans hR)
  let w:=u0 ⟨e',he'U⟩
  let F:=londonOddFriedrichsFormInverseCLM μ hDim b
  let P:=londonOddDirichletProjectionCLM μ hDim b L R
  have hUW:‖u-w‖<ε/4:=by
    change ‖F (londonC6SourceLp μ hDim e he)-F (londonC6SourceLp μ hDim e' he')‖<_
    rw [←map_sub]
    have H:=london_odd_actual_form_inverse_bound μ hDim b (londonC6SourceLp μ hDim e he-londonC6SourceLp μ hDim e' he')
    change ‖F (londonC6SourceLp μ hDim e he-londonC6SourceLp μ hDim e' he')‖≤_ at H
    have HD:=actual_london_canonical_source_orientation_lipschitz μ hDim e e' he he'
    have hN:‖e-e'‖<r:=by simpa [mem_ball,dist_eq_norm] using hn
    have HH:=mul_le_mul_of_nonneg_left HD (show 0≤(2:ℝ) by norm_num)
    unfold r at hN
    linarith only [H,HH,hN]
  have hpBound:‖P u-P w‖≤‖u-w‖:=by rw [←map_sub];exact london_odd_projection_contract μ hDim b L R (u-w)
  change ‖P u-u‖<ε
  have hTriangle:‖P u-u‖≤‖P u-P w‖+(‖P w-w‖+‖w-u‖):=by
    rw [show P u-u=(P u-P w)+((P w-w)+(w-u)) by abel]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  change ‖P w-w‖<ε/2 at hp0
  rw [norm_sub_rev w u] at hTriangle
  linarith only [hTriangle,hpBound,hp0,hUW]

#print axioms actual_london_canonical_source_orientation_lipschitz
#print axioms actual_london_uniform_orientation_projection
end
end LondonLower
