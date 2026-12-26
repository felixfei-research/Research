import LondonActualNeutralLocalGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonAtomicRotateL2 (A:E≃ₗᵢ[ℝ] E):
    Lp ℝ 2 μ→ₗᵢ[ℝ] Lp ℝ 2 μ:=
  Lp.compMeasurePreservingₗᵢ ℝ A (london_orthogonal_haar_preserves μ A)

def londonAtomicRotateGradCLM (A:E≃ₗᵢ[ℝ] E):
    Lp E 2 μ→L[ℝ] Lp E 2 μ:=
  (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ).comp
    (Lp.compMeasurePreservingₗᵢ ℝ A (london_orthogonal_haar_preserves μ A)).toContinuousLinearMap

def londonAtomicRotateGraph (A:E≃ₗᵢ[ℝ] E):LondonAtomicH1Graph μ→L[ℝ] LondonAtomicH1Graph μ:=
  ((londonAtomicRotateL2 μ A).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ))).prod
    ((londonAtomicRotateGradCLM μ A).comp (ContinuousLinearMap.snd ℝ (Lp ℝ 2 μ) (Lp E 2 μ)))

lemma london_atomic_rotate_graph_ae (A:E≃ₗᵢ[ℝ] E)(u:LondonAtomicH1Graph μ):
    let p:=londonAtomicRotateGraph μ A u
    (∀ᵐx:E ∂μ,p.1 x=u.1 (A x)) ∧ (∀ᵐx:E ∂μ,p.2 x=A.symm (u.2 (A x))):=by
  constructor
  · exact Lp.coeFn_compMeasurePreserving u.1 (london_orthogonal_haar_preserves μ A)
  · let v:Lp E 2 μ:=Lp.compMeasurePreserving A (london_orthogonal_haar_preserves μ A) u.2
    have h1:=A.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp v
    have h2:=Lp.coeFn_compMeasurePreserving u.2 (london_orthogonal_haar_preserves μ A)
    filter_upwards [h1,h2] with x hx hy
    change (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp v) x=_
    rw [hx]
    exact congrArg A.symm hy

lemma london_atomic_gradient_rotation (A:E≃ₗᵢ[ℝ] E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(x:E):
    londonAtomicGradient (f ∘ A) x=A.symm (londonAtomicGradient f (A x)):=by
  have HA:HasFDerivAt A A.toContinuousLinearEquiv.toContinuousLinearMap x:=A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have H:=((london_atomic_gradient_actual f hf).2 (A x)).comp x HA
  have HH:HasFDerivAt (f ∘ A) (innerSL ℝ (A.symm (londonAtomicGradient f (A x)))) x:=by
    convert H using 1
    ext v
    change ⟪A.symm (londonAtomicGradient f (A x)),v⟫_ℝ = ⟪londonAtomicGradient f (A x),A v⟫_ℝ
    exact A.symm.inner_map_eq_flip _ _
  exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (f ∘ A) (hf.comp A.contDiff)).2 x).unique HH)

theorem actual_london_neutral_dirichlet_rotation_domain (A:E≃ₗᵢ[ℝ] E)(ℓ:ℝ)
    (u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ):
    londonAtomicRotateGraph μ A u∈londonAtomicDirichlet μ ℓ:=by
  let M:=londonAtomicRotateGraph μ A
  let S:Set (LondonAtomicH1Graph μ):=M ⁻¹' (londonAtomicDirichlet μ ℓ:Set (LondonAtomicH1Graph μ))
  have hS:IsClosed S:=(london_atomic_dirichlet_closed μ ℓ).preimage M.continuous
  have hCore:(londonAtomicDirichletCore μ ℓ:Set (LondonAtomicH1Graph μ))⊆S:=by
    intro p hp
    obtain ⟨f,hf,hF,⟨r,hr,hSupp⟩,rfl⟩:=hp
    let g:=f ∘ A
    have hg:ContDiff ℝ 1 g:=hf.comp A.contDiff
    have hG:HasCompactSupport g:=HasCompactSupport.intro (isCompact_closedBall (0:E) r) (fun x hx=>by
      have H:r≤‖x‖:=le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using hx)
      exact hSupp (A x) (by simpa using H))
    have hEq:M (londonAtomicLiteralGraph μ f hf hF)=londonAtomicLiteralGraph μ g hg hG:=by
      have H:=london_atomic_rotate_graph_ae μ A (londonAtomicLiteralGraph μ f hf hF)
      have hFM:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hF
      have hFae:∀ᵐx:E ∂μ,(hFM.toLp f) (A x)=f (A x):=
        (london_orthogonal_haar_preserves μ A).quasiMeasurePreserving.ae hFM.coeFn_toLp
      have hGae:∀ᵐx:E ∂μ,((london_atomic_grad_memLp μ f hf hF).toLp _) (A x)=londonAtomicGradient f (A x):=
        (london_orthogonal_haar_preserves μ A).quasiMeasurePreserving.ae (london_atomic_grad_memLp μ f hf hF).coeFn_toLp
      apply Prod.ext
      · apply Lp.ext
        filter_upwards [H.1,hFae,(hg.continuous.memLp_of_hasCompactSupport hG).coeFn_toLp] with x hx hy hz
        change (M (londonAtomicLiteralGraph μ f hf hF)).1 x=((hg.continuous.memLp_of_hasCompactSupport hG).toLp _) x
        rw [hx,hz]
        exact hy
      · apply Lp.ext
        filter_upwards [H.2,hGae,(london_atomic_grad_memLp μ g hg hG).coeFn_toLp] with x hx hy hz
        change (M (londonAtomicLiteralGraph μ f hf hF)).2 x=((london_atomic_grad_memLp μ g hg hG).toLp _) x
        rw [hx,hz,london_atomic_gradient_rotation A f hf x]
        exact congrArg A.symm hy
    change M (londonAtomicLiteralGraph μ f hf hF)∈londonAtomicDirichlet μ ℓ
    rw [hEq]
    exact london_atomic_dirichlet_core_mem μ ℓ r hr g hg hG (fun x hx=>hSupp (A x) (by simpa using hx))
  exact closure_minimal hCore hS hu

lemma london_atomic_rotate_cov_ae (A:E≃ₗᵢ[ℝ] E)(u:LondonAtomicH1Graph μ):
    ∀ᵐx:E ∂μ,(londonAtomicCovCLM μ (londonAtomicRotateGraph μ A u)) x=
      A.symm ((londonAtomicCovCLM μ u) (A x)):=by
  let p:=londonAtomicRotateGraph μ A u
  have H:=london_atomic_rotate_graph_ae μ A u
  have D:∀ᵐx:E ∂μ,(londonAtomicCovCLM μ u) (A x)=u.2 (A x)+u.1 (A x)•londonGroundRadial (A x):=
    (london_orthogonal_haar_preserves μ A).quasiMeasurePreserving.ae (london_atomic_cov_ae μ u)
  filter_upwards [H.1,H.2,london_atomic_cov_ae μ p,D] with x h1 h2 h3 h4
  change (londonAtomicCovCLM μ p) x=_
  rw [h3,h4,h1,h2,map_add,map_smul]
  have HH:londonGroundRadial x=A.symm (londonGroundRadial (A x)):=by
    unfold londonGroundRadial
    rw [map_smul,A.norm_map,A.symm_apply_apply]
  rw [←HH]

theorem actual_london_neutral_rotation_energy (A:E≃ₗᵢ[ℝ] E)(u:LondonAtomicH1Graph μ):
    ‖(londonAtomicRotateGraph μ A u).1‖=‖u.1‖ ∧
      londonAtomicGraphEnergy μ (londonAtomicRotateGraph μ A u)=londonAtomicGraphEnergy μ u:=by
  refine ⟨(londonAtomicRotateL2 μ A).norm_map u.1,?_⟩
  unfold londonAtomicGraphEnergy
  rw [london_atomic_cov_l2_norm_coe μ,london_atomic_cov_l2_norm_coe μ]
  congr 1
  let Ae:E≃ᵐ E:=A.toHomeomorph.toMeasurableEquiv
  have hP:MeasurePreserving Ae μ μ:=london_orthogonal_haar_preserves μ A
  calc
    _=∫x:E,‖(londonAtomicCovCLM μ u) (A x)‖^2 ∂μ:=by
      apply integral_congr_ae
      filter_upwards [london_atomic_rotate_cov_ae μ A u] with x hx
      rw [hx,A.symm.norm_map]
    _=_:=hP.integral_comp' (fun x=>‖(londonAtomicCovCLM μ u) x‖^2)

lemma london_atomic_rotate_shell (A:E≃ₗᵢ[ℝ] E)(W:E→ℝ)(hRad:∀x:E,W (A x)=W x)(u:LondonAtomicH1Graph μ):
    londonAtomicShellExpectation μ W (londonAtomicRotateGraph μ A u).1=londonAtomicShellExpectation μ W u.1:=by
  let Ae:E≃ᵐ E:=A.toHomeomorph.toMeasurableEquiv
  have hP:MeasurePreserving Ae μ μ:=london_orthogonal_haar_preserves μ A
  unfold londonAtomicShellExpectation
  calc
    _=∫x:E,W (A x)*(u.1 (A x))^2 ∂μ:=by
      apply integral_congr_ae
      filter_upwards [(london_atomic_rotate_graph_ae μ A u).1] with x hx
      rw [hx,hRad]
    _=_:=hP.integral_comp' (fun x=>W x*(u.1 x)^2)

lemma london_atomic_rotate_ground_overlap (hDim:Module.finrank ℝ E=3)(A:E≃ₗᵢ[ℝ] E)(u:LondonAtomicH1Graph μ):
    ⟪(londonAtomicRotateGraph μ A u).1,londonAtomicGroundL2 μ hDim⟫_ℝ=⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ:=by
  let Ae:E≃ᵐ E:=A.toHomeomorph.toMeasurableEquiv
  have hP:MeasurePreserving Ae μ μ:=london_orthogonal_haar_preserves μ A
  have hG:∀x:E,londonHydrogenOrbital μ (A x)=londonHydrogenOrbital μ x:=by
    intro x;unfold londonHydrogenOrbital londonHydrogenRaw;rw [A.norm_map]
  have hGA:∀ᵐx:E ∂μ,(londonAtomicGroundL2 μ hDim) (A x)=londonHydrogenOrbital μ (A x):=
    hP.quasiMeasurePreserving.ae (londonAtomicGroundMemLp μ hDim).coeFn_toLp
  rw [L2.inner_def,L2.inner_def]
  calc
    _=∫x:E,inner ℝ (u.1 (A x)) ((londonAtomicGroundL2 μ hDim) (A x)) ∂μ:=by
      apply integral_congr_ae
      filter_upwards [(london_atomic_rotate_graph_ae μ A u).1,(londonAtomicGroundMemLp μ hDim).coeFn_toLp,hGA] with x h1 h2 h3
      change (londonAtomicGroundL2 μ hDim) x=londonHydrogenOrbital μ x at h2
      rw [h1,h2,h3,hG]
    _=_:=hP.integral_comp' (fun x=>inner ℝ (u.1 x) ((londonAtomicGroundL2 μ hDim) x))

/-- For any radially invariant shell and any normalized positive-overlap
simple local minimizer, every orthogonal spatial rotation leaves its
actual L² wave and actual gradient graph fixed. -/
theorem actual_london_neutral_minimizer_rotation_invariant (hDim:Module.finrank ℝ E=3)
    (W:E→ℝ)(hRad:∀(A:E≃ₗᵢ[ℝ] E)(x:E),W (A x)=W x)(ℓ:ℝ)(u:LondonAtomicH1Graph μ)
    (hu:u∈londonAtomicDirichlet μ ℓ)(hMu:‖u.1‖=1)
    (hU:0<⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ)
    (hUnique:∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→‖v.1‖=1→
      londonNeutralShellEnergy μ W v=londonNeutralShellEnergy μ W u→0<⟪v.1,londonAtomicGroundL2 μ hDim⟫_ℝ→u=v):
    ∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A u=u:=by
  intro A
  have H:=actual_london_neutral_rotation_energy μ A u
  symm
  apply hUnique _ (actual_london_neutral_dirichlet_rotation_domain μ A ℓ u hu) (H.1.trans hMu)
  · unfold londonNeutralShellEnergy
    rw [H.2,london_atomic_rotate_shell μ A W (hRad A)]
  · rw [london_atomic_rotate_ground_overlap μ hDim A u]
    exact hU

#print axioms actual_london_neutral_dirichlet_rotation_domain
#print axioms actual_london_neutral_rotation_energy
#print axioms actual_london_neutral_minimizer_rotation_invariant
end
end LondonLower
