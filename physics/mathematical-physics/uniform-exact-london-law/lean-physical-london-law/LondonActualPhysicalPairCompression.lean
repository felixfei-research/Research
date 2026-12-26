import LondonActualFiniteTwoSiteOperator
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {A B:Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma london_physical_orthonormal_compression {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    {J:Type*}[Fintype J][DecidableEq J](u:J→H)(hOrtho:∀i j,⟪u i,u j⟫_ℝ=if i=j then 1 else 0)
    (M:H→ₗ[ℝ]H){C:ℝ}(hM:∀u,‖M u‖≤C*‖u‖)(f:J→ℝ):
    (∑i:J,(∑j:J,⟪u i,M (u j)⟫_ℝ*f j)^2)≤C^2*∑i:J,(f i)^2:=by
  let v:=∑j:J,f j•u j
  have hv:‖v‖^2=∑j:J,(f j)^2:=by
    rw [←real_inner_self_eq_norm_sq]
    unfold v
    rw [sum_inner]
    apply Finset.sum_congr rfl;intro i _
    rw [real_inner_smul_left,inner_sum,Finset.mul_sum]
    simp_rw [real_inner_smul_right,hOrtho]
    rw [show (∑j:J,f i*(f j*(if i=j then 1 else 0)))=∑j:J,if i=j then f i*f j else 0 by
      apply Finset.sum_congr rfl;intro j _;split <;> ring]
    simp [Finset.sum_ite_eq,pow_two]
  have hRow(i:J):(∑j:J,⟪u i,M (u j)⟫_ℝ*f j)=⟪u i,M v⟫_ℝ:=by
    unfold v
    rw [_root_.map_sum,inner_sum]
    simp_rw [map_smul,real_inner_smul_right]
    apply Finset.sum_congr rfl;intro j _;ring
  have hNorm:=hM v
  have hN:=pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [mul_pow,hv] at hN
  simp_rw [hRow]
  have bessel:=((orthonormal_iff_ite.mpr hOrtho):Orthonormal ℝ u).sum_inner_products_le (s:=Finset.univ) (M v)
  simp only [Real.norm_eq_abs,sq_abs] at bessel
  exact bessel.trans hN

def londonPhysicalPairMatrix (u:A→Lp ℝ 2 μ)(v:B→Lp ℝ 2 μ)(V:E×E→ℝ)(hV:Measurable V)
    {C:ℝ}(hC:0≤C)(hVB:∀p,|V p|≤C)(i j:A×B):ℝ:=
  ⟪londonL2Tensor μ (u i.1) (v i.2),londonBoundedScalarL2 (μ.prod μ) V hV hC hVB (londonL2Tensor μ (u j.1) (v j.2))⟫_ℝ

/-- The literal physical two-electron multiplication matrix, in
arbitrary finite L² orbital families, is an actual orthonormal
compression with the same operator bound as the physical potential. -/
theorem actual_london_physical_pair_compression (u:A→Lp ℝ 2 μ)(v:B→Lp ℝ 2 μ)
    (hu:∀i j,⟪u i,u j⟫_ℝ=if i=j then 1 else 0)(hv:∀i j,⟪v i,v j⟫_ℝ=if i=j then 1 else 0)
    (V:E×E→ℝ)(hV:Measurable V){C:ℝ}(hC:0≤C)(hVB:∀p,|V p|≤C)(f:A×B→ℝ):
    (∑i:A×B,(∑j:A×B,londonPhysicalPairMatrix μ u v V hV hC hVB i j*f j)^2)≤C^2*∑i:A×B,(f i)^2:=by
  let U:=fun i:A×B=>londonL2Tensor μ (u i.1) (v i.2)
  have hU(i j:A×B):⟪U i,U j⟫_ℝ=if i=j then 1 else 0:=by
    unfold U
    rw [actual_london_l2_tensor_inner,hu,hv]
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    by_cases h:i=j <;> by_cases H:k=l <;> simp [h,H]
  exact london_physical_orthonormal_compression U hU (londonBoundedScalarL2Linear (μ.prod μ) V hV hC hVB)
    (london_bounded_scalar_l2_norm (μ.prod μ) V hV hC hVB) f

lemma london_physical_pair_matrix_integral (u:A→Lp ℝ 2 μ)(v:B→Lp ℝ 2 μ)(V:E×E→ℝ)
    (hV:Measurable V){C:ℝ}(hC:0≤C)(hVB:∀p,|V p|≤C)(i j:A×B):
    Integrable (fun p:E×E=>V p*u i.1 p.1*u j.1 p.1*v i.2 p.2*v j.2 p.2) (μ.prod μ) ∧
    londonPhysicalPairMatrix μ u v V hV hC hVB i j=
      ∫p:E×E,V p*u i.1 p.1*u j.1 p.1*v i.2 p.2*v j.2 p.2 ∂μ.prod μ:=by
  let U:=londonL2Tensor μ (u i.1) (v i.2)
  let W:=londonL2Tensor μ (u j.1) (v j.2)
  let M:=londonBoundedScalarL2 (μ.prod μ) V hV hC hVB W
  have hI:Integrable (fun p:E×E=>U p*M p) (μ.prod μ):=(Lp.memLp U).integrable_mul (Lp.memLp M)
  have H:(fun p:E×E=>U p*M p)=ᶠ[ae (μ.prod μ)] fun p:E×E=>V p*u i.1 p.1*u j.1 p.1*v i.2 p.2*v j.2 p.2:=by
    filter_upwards [london_l2_tensor_ae μ (u i.1) (v i.2),london_l2_tensor_ae μ (u j.1) (v j.2),
      (london_bounded_scalar_multiplier_memLp (μ.prod μ) V hV hC hVB W).coeFn_toLp] with p hU hW hM
    change U p=_ at hU
    change W p=_ at hW
    change M p=_ at hM
    rw [hU,hM,hW,smul_eq_mul]
    ring
  refine ⟨hI.congr H,?_⟩
  unfold londonPhysicalPairMatrix
  rw [L2.inner_def]
  change (∫p:E×E,⟪U p,M p⟫_ℝ ∂μ.prod μ)=_
  simp only [RCLike.inner_apply,RCLike.conj_to_real,mul_comm (M _)]
  exact integral_congr_ae H

lemma london_physical_pair_matrix_symm (u:A→Lp ℝ 2 μ)(v:B→Lp ℝ 2 μ)(V:E×E→ℝ)
    (hV:Measurable V){C:ℝ}(hC:0≤C)(hVB:∀p,|V p|≤C)(i j:A×B):
    londonPhysicalPairMatrix μ u v V hV hC hVB i j=londonPhysicalPairMatrix μ u v V hV hC hVB j i:=by
  rw [(london_physical_pair_matrix_integral μ u v V hV hC hVB i j).2,(london_physical_pair_matrix_integral μ u v V hV hC hVB j i).2]
  apply integral_congr_ae
  filter_upwards [] with p
  ring

variable {S:Type*} [Fintype S] [DecidableEq S]
variable (J:S→Type*) [∀s,Fintype (J s)] [∀s,DecidableEq (J s)]

/-- Literal arbitrary bounded two-site multiplication matrix in the
full physical product Haar space, with exact spectator overlaps. -/
theorem actual_london_tensor_physical_pair_matrix
    (u:(s:S)→J s→Lp ℝ 2 μ)(hOrtho:∀s i j,⟪u s i,u s j⟫_ℝ=if i=j then 1 else 0)
    (s t:S)(hst:s≠t)(V:E×E→ℝ)(hV:Measurable V){C:ℝ}(hC:0≤C)(hVB:∀p,|V p|≤C)
    (c d:(k:S)→J k):
    Integrable (fun x:S→E=>V (x s,x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k))) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,V (x s,x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k)) ∂Measure.pi (fun _:S=>μ))=
      londonPhysicalPairMatrix μ (u s) (u t) V hV hC hVB (c s,c t) (d s,d t)*londonTensorSpectators J s t c d:=by
  let f:=fun k x=>u k (c k) x*u k (d k) x
  let P:=fun x z:E=>V (x,z)*f s x*f t z
  have hf(k:S):Integrable (f k) μ:=(Lp.memLp (u k (c k))).integrable_mul (Lp.memLp (u k (d k)))
  have hMat:=london_physical_pair_matrix_integral μ (u s) (u t) V hV hC hVB (c s,c t) (d s,d t)
  have hE:(fun p:E×E=>P p.1 p.2)=(fun p:E×E=>V p*u s (c s) p.1*u s (d s) p.1*u t (c t) p.2*u t (d t) p.2):=by
    funext p;unfold P f;ring
  have hP:Integrable (fun p:E×E=>P p.1 p.2) (μ.prod μ):=hE.symm ▸ hMat.1
  have H:=actual_london_pair_integral_factor μ f hf P hP s t hst
  have he:(fun x:S→E=>V (x s,x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k)))=
    londonPairOrbitalProduct f P s t:=by
    funext x
    unfold londonPairOrbitalProduct P
    rw [mul_assoc,←Finset.prod_mul_distrib]
    change V (x s,x t)*(∏k:S,f k (x k))=_
    have hs:s∈(Finset.univ:Finset S):=Finset.mem_univ _
    have ht:t∈(Finset.univ:Finset S).erase s:=Finset.mem_erase.mpr ⟨Ne.symm hst,Finset.mem_univ _⟩
    rw [←Finset.mul_prod_erase _ _ hs,←Finset.mul_prod_erase _ _ ht]
    ring
  rw [he]
  refine ⟨H.1,?_⟩
  rw [H.2,hE,←hMat.2]
  unfold londonTensorSpectators
  simp_rw [f,london_l2_mass_pairing,hOrtho]

#print axioms actual_london_physical_pair_compression
#print axioms actual_london_tensor_physical_pair_matrix
end
end LondonLower
