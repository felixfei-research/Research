import LondonActualFinitePhysicalDipoleLower
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

/-- Exact physical equality between the global compressed mode kernel
and the actual local odd-pair dipole source pairing. The cutoff
coincides on the actual Dirichlet supports, not by a formal replacement. -/
theorem actual_london_dipole_mode_source_identity
    (b:OrthonormalBasis (Fin 3) ℝ E)(y:S→E)(ell:S→ℝ)(hEll:∀s,0≤ell s)
    (u:(s:S)→Option (I s)→LondonAtomicH1Graph μ)
    (hSupp:∀s,(u s none)∈londonAtomicDirichlet μ (ell s))
    (s t:S)(hst:s≠t)(hr:0<dist (y s) (y t))(i:I s)(j:I t)
    (hD:MemLp (londonLocalPairDipoleSource μ (‖y s-y t‖⁻¹•(y s-y t)) (u s none) (u t none)) 2 (μ.prod μ)):
    let χ:=londonLocalCoordinate b ell
    let D:=fun a:S×Fin 3=>londonPhysicalCoordinateMatrix μ (fun t=>(u a.1 t).1)
      (χ a) (london_local_coordinate_measurable b ell a) (hEll a.1) (london_local_coordinate_bound b ell hEll a)
    let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
    let K:=londonModeDipoleKernel (fun i:Σs:S,I s=>i.1) T (fun i k=>D (i.1,k) (some i.2) none)
    K ⟨s,i⟩ ⟨t,j⟩=(dist (y s) (y t)^3)⁻¹*
      ⟪hD.toLp _,londonL2Tensor μ (u s (some i)).1 (u t (some j)).1⟫_ℝ:=by
  intro χ D T K
  let f:=fun x:E=>(u s none).1 x*(u s (some i)).1 x
  let g:=fun x:E=>(u t none).1 x*(u t (some j)).1 x
  let V:=londonPhysicalTruncatedDipole T χ s t
  let e:=‖y s-y t‖⁻¹•(y s-y t)
  let U:=fun p:E×E=>londonDipoleAngular e p.1 p.2*(u s none).1 p.1*(u t none).1 p.2
  let G:=fun p:E×E=>V p*f p.1*g p.2
  let H:=fun k l:Fin 3=>fun p:E×E=>T (s,k) (t,l)*((χ (s,k) p.1*(u s (some i)).1 p.1*(u s none).1 p.1)*
    (χ (t,l) p.2*(u t (some j)).1 p.2*(u t none).1 p.2))
  have hI(k l:Fin 3):Integrable (H k l) (μ.prod μ):=
    ((london_tensor_weighted_orbit_integrable μ (u s (some i)).1 (u s none).1 (χ (s,k)) (london_local_coordinate_measurable b ell _) (hEll s) (london_local_coordinate_bound b ell hEll _)).mul_prod
     (london_tensor_weighted_orbit_integrable μ (u t (some j)).1 (u t none).1 (χ (t,l)) (london_local_coordinate_measurable b ell _) (hEll t) (london_local_coordinate_bound b ell hEll _))).const_mul _
  have hG:G=(fun p:E×E=>∑k:Fin 3,∑l:Fin 3,H k l p):=by
    funext p
    unfold G V londonPhysicalTruncatedDipole
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    unfold H f g
    ring
  have hRead:(∫p:E×E,G p ∂μ.prod μ)=K ⟨s,i⟩ ⟨t,j⟩:=by
    rw [hG,integral_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>hI k l))]
    simp_rw [integral_finset_sum _ (fun l _=>hI _ l)]
    unfold K londonModeDipoleKernel
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    unfold H D londonPhysicalCoordinateMatrix
    rw [integral_const_mul,integral_prod_mul (fun x:E=>χ (s,k) x*(u s (some i)).1 x*(u s none).1 x)
      (fun x:E=>χ (t,l) x*(u t (some j)).1 x*(u t none).1 x),
      ←london_physical_coordinate_pairing μ (u s (some i)).1 (u s none).1 (χ (s,k)) (london_local_coordinate_measurable b ell _) (hEll s) (london_local_coordinate_bound b ell hEll _),
      ←london_physical_coordinate_pairing μ (u t (some j)).1 (u t none).1 (χ (t,l)) (london_local_coordinate_measurable b ell _) (hEll t) (london_local_coordinate_bound b ell hEll _)]
    ring
  have hSuppS:∀ᵐp:E×E ∂μ.prod μ,ell s≤‖p.1‖→(u s none).1 p.1=0:=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (actual_london_dirichlet_zero_exterior μ _ _ (hSupp s))
  have hSuppT:∀ᵐp:E×E ∂μ.prod μ,ell t≤‖p.2‖→(u t none).1 p.2=0:=
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (actual_london_dirichlet_zero_exterior μ _ _ (hSupp t))
  have hEq:G=ᶠ[ae (μ.prod μ)](fun p:E×E=>(dist (y s) (y t)^3)⁻¹*(hD.toLp _ p*londonL2Tensor μ (u s (some i)).1 (u t (some j)).1 p)):=by
    filter_upwards [hSuppS,hSuppT,hD.coeFn_toLp,london_l2_tensor_ae μ (u s (some i)).1 (u t (some j)).1] with p hp hq hU hL
    rw [hU,hL]
    change V p*f p.1*g p.2=(dist (y s) (y t)^3)⁻¹*(U p*((u s (some i)).1 p.1*(u t (some j)).1 p.2))
    by_cases h1:ell s≤‖p.1‖
    · simp [f,U,hp h1]
    · by_cases h2:ell t≤‖p.2‖
      · simp [g,U,hq h2]
      · have hV:=actual_london_local_dipole_cartesian b y ell s t hst hr p.1 p.2 (le_of_not_ge h1) (le_of_not_ge h2)
        change V p=(‖y s-y t‖^3)⁻¹*londonDipoleAngular e p.1 p.2 at hV
        rw [dist_eq_norm,hV]
        unfold f g U
        ring
  rw [←hRead,integral_congr_ae hEq,integral_const_mul,L2.inner_def]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,mul_comm]

#print axioms actual_london_dipole_mode_source_identity
end
end LondonLower
