import LondonActualPhysicalPairCompression
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (J:S→Type*) [∀s,Fintype (J s)] [∀s,DecidableEq (J s)]

lemma london_tensor_pair_expectation (s t:S)(hst:s≠t)(A:(J s×J t)→(J s×J t)→ℝ)
    (u v:EuclideanSpace ℝ ((s:S)→J s)):
    ⟪u,londonFiniteTensorPairOperator J s t A v⟫_ℝ=
      ∑c:((k:S)→J k),∑d:((k:S)→J k),u c*v d*A (c s,c t) (d s,d t)*londonTensorSpectators J s t c d:=by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,london_finite_tensor_pair_apply,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro c _
  have H:=london_tensor_spectator_sum J s t hst c (fun i j d=>u c*v d*A (c s,c t) (i,j))
  rw [H]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring

/-- Exact expectation of arbitrary bounded physical pair potential
on literal many-body finite tensor wave, with operator readout on
the true two-site compressed Hilbert space. -/
theorem actual_london_tensor_physical_pair_expectation
    (u:(s:S)→J s→Lp ℝ 2 μ)(hOrtho:∀s i j,⟪u s i,u s j⟫_ℝ=if i=j then 1 else 0)
    (s t:S)(hst:s≠t)(V:E×E→ℝ)(hV:Measurable V){C:ℝ}(hC:0≤C)(hVB:∀p,|V p|≤C)
    (v:EuclideanSpace ℝ ((s:S)→J s)):
    let M:=londonFiniteTensorPairOperator J s t (londonPhysicalPairMatrix μ (u s) (u t) V hV hC hVB)
    Integrable (fun x:S→E=>V (x s,x t)*(londonTensorProductWave μ J u v x)^2) (Measure.pi (fun _:S=>μ)) ∧
      (∫x:S→E,V (x s,x t)*(londonTensorProductWave μ J u v x)^2 ∂Measure.pi (fun _:S=>μ))=⟪v,M v⟫_ℝ:=by
  intro M
  let A:=fun (c d:(k:S)→J k) (x:S→E)=>V (x s,x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k))
  have hA(c d:(k:S)→J k):Integrable (A c d) (Measure.pi (fun _:S=>μ)):=
    (actual_london_tensor_physical_pair_matrix μ J u hOrtho s t hst V hV hC hVB c d).1
  have hEq:(fun x:S→E=>V (x s,x t)*(londonTensorProductWave μ J u v x)^2)=
    fun x:S→E=>∑c:((k:S)→J k),∑d:((k:S)→J k),(v c*v d)*A c d x:=by
    funext x
    unfold londonTensorProductWave
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro c _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro d _
    unfold A;ring
  rw [hEq]
  refine ⟨integrable_finset_sum _ (fun c _=>integrable_finset_sum _ (fun d _=>(hA c d).const_mul _)),?_⟩
  rw [integral_finset_sum _ (fun c _=>integrable_finset_sum _ (fun d _=>(hA c d).const_mul _))]
  simp_rw [integral_finset_sum _ (fun d _=>(hA _ d).const_mul _),integral_const_mul]
  unfold M
  rw [london_tensor_pair_expectation J s t hst]
  apply Finset.sum_congr rfl;intro c _
  apply Finset.sum_congr rfl;intro d _
  rw [(actual_london_tensor_physical_pair_matrix μ J u hOrtho s t hst V hV hC hVB c d).2]
  ring

variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

/-- The actual residual pair compression has exactly vanishing blocks
whenever either site is vacuum on both bra and ket. Both exact Newton
single-vacuum cancellations are made on the actual localized ground
densities, not assumed matrix sparsity. -/
theorem actual_london_taylor_pair_vacuum_matrix
    (hDim:Module.finrank ℝ E=3)(u:(s:S)→Option (I s)→LondonAtomicH1Graph μ)
    (ell:S→ℝ)(hEll:∀s,0≤ell s)
    (hSupp:∀s,u s none∈londonAtomicDirichlet μ (ell s))
    (hMg:∀s,‖(u s none).1‖=1)
    (hRot:∀s:S,∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A (u s none)=u s none)
    (a:E)(ha:0<‖a‖)(s t:S)(hLs:ell s≤‖a‖/10)(hRs:ell t≤‖a‖/10):
    let V:=londonNeutralTaylorResidual a (ell s) (ell t)
    let C:=londonNeutralTaylorBound a (ell s) (ell t)
    let hC:0≤C:=by unfold C londonNeutralTaylorBound;exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hEll s)) (hEll t)) (add_nonneg (hEll s) (hEll t))) (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
    let M:=londonPhysicalPairMatrix μ (fun i=>(u s i).1) (fun j=>(u t j).1) V
      (london_neutral_taylor_measurable a _ _) hC (actual_london_neutral_taylor_bound a ha (hEll s) (hEll t) hLs hRs)
    (∀i j,M (none,i) (none,j)=0) ∧ (∀i j,M (i,none) (j,none)=0):=by
  intro V C hC M
  have hMat(i j:Option (I s)×Option (I t)):=london_physical_pair_matrix_integral μ (fun i=>(u s i).1) (fun j=>(u t j).1)
      V (london_neutral_taylor_measurable a _ _) hC (actual_london_neutral_taylor_bound a ha (hEll s) (hEll t) hLs hRs) i j
  constructor
  · intro i j
    unfold M
    rw [(hMat (none,i) (none,j)).2]
    rw [show (fun p:E×E=>V p*(u s none).1 p.1*(u s none).1 p.1*(u t i).1 p.2*(u t j).1 p.2)=
      fun p:E×E=>((u t i).1 p.2*(u t j).1 p.2)*((u s none).1 p.1^2*V p) by funext p;ring]
    have hInt:Integrable (fun p:E×E=>((u t i).1 p.2*(u t j).1 p.2)*((u s none).1 p.1^2*V p)) (μ.prod μ):=by
      convert (hMat (none,i) (none,j)).1 using 1
      funext p;ring
    rw [integral_prod_symm _ hInt]
    simp_rw [integral_const_mul]
    have H(z:E):(∫x:E,(u s none).1 x^2*V (x,z) ∂μ)=0:=
      actual_london_neutral_taylor_single_vacuum_zero μ hDim (u s none) (hEll s) (hEll t) (hSupp s) (hMg s) (hRot s) a ha hLs hRs z
    simp_rw [H,mul_zero,integral_zero]
  · intro i j
    unfold M
    rw [(hMat (i,none) (j,none)).2]
    rw [show (fun p:E×E=>V p*(u s i).1 p.1*(u s j).1 p.1*(u t none).1 p.2*(u t none).1 p.2)=
      fun p:E×E=>((u s i).1 p.1*(u s j).1 p.1)*((u t none).1 p.2^2*V p) by funext p;ring]
    have hInt:Integrable (fun p:E×E=>((u s i).1 p.1*(u s j).1 p.1)*((u t none).1 p.2^2*V p)) (μ.prod μ):=by
      convert (hMat (i,none) (j,none)).1 using 1
      funext p;ring
    rw [integral_prod _ hInt]
    simp_rw [integral_const_mul]
    have H(x:E):(∫z:E,(u t none).1 z^2*V (x,z) ∂μ)=0:=by
      have H:=actual_london_neutral_taylor_single_vacuum_zero μ hDim (u t none) (hEll t) (hEll s) (hSupp t) (hMg t) (hRot t) (-a)
        (by simpa using ha) (by simpa using hRs) (by simpa using hLs) x
      have Hswap:(fun z:E=>(u t none).1 z^2*londonNeutralTaylorResidual (-a) (ell t) (ell s) (z,x))=
        fun z:E=>(u t none).1 z^2*V (x,z):=by
        funext z
        rw [london_neutral_taylor_swap a (ell s) (ell t) (x,z)]
      rwa [Hswap] at H
    simp_rw [H,mul_zero,integral_zero]

#print axioms actual_london_tensor_physical_pair_expectation
#print axioms actual_london_taylor_pair_vacuum_matrix
end
end LondonLower
