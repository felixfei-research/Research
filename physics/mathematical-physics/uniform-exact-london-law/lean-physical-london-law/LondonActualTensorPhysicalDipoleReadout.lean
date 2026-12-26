import LondonActualTensorPairExpectation
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (J:S→Type*) [∀s,Fintype (J s)] [∀s,DecidableEq (J s)]

def londonTensorProductWave (u:(s:S)→J s→Lp ℝ 2 μ)(v:EuclideanSpace ℝ ((s:S)→J s))(x:S→E):ℝ:=
  ∑c:((s:S)→J s),v c*∏s:S,u s (c s) (x s)

lemma london_tensor_weighted_orbit_integrable (u v:Lp ℝ 2 μ)(χ:E→ℝ)(hχ:Measurable χ){C:ℝ}(hC:0≤C)(hB:∀x,|χ x|≤C):
    Integrable (fun x:E=>χ x*u x*v x) μ:=by
  let M:=londonBoundedScalarL2 μ χ hχ hC hB v
  apply ((Lp.memLp u).integrable_mul (Lp.memLp M)).congr
  filter_upwards [(london_bounded_scalar_multiplier_memLp μ χ hχ hC hB v).coeFn_toLp] with x hx
  change M x=_ at hx
  change u x*M x=_
  rw [hx,smul_eq_mul]
  ring

/-- Physical two-site coordinate factors in the actual many-body
product Haar measure equal their compressed one-site matrix product,
including exact spectator overlap. -/
theorem actual_london_tensor_coordinate_matrix_integral
    (u:(s:S)→J s→Lp ℝ 2 μ)(hOrtho:∀s i j,⟪u s i,u s j⟫_ℝ=if i=j then 1 else 0)
    (s t:S)(hst:s≠t)(χ ψ:E→ℝ)(hχ:Measurable χ)(hψ:Measurable ψ)
    {C D:ℝ}(hC:0≤C)(hD:0≤D)(hχB:∀x,|χ x|≤C)(hψB:∀x,|ψ x|≤D)
    (c d:(k:S)→J k):
    Integrable (fun x:S→E=>χ (x s)*ψ (x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k))) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,χ (x s)*ψ (x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k)) ∂Measure.pi (fun _:S=>μ))=
      londonPhysicalCoordinateMatrix μ (u s) χ hχ hC hχB (c s) (d s)*
      londonPhysicalCoordinateMatrix μ (u t) ψ hψ hD hψB (c t) (d t)*londonTensorSpectators J s t c d:=by
  let f:=fun k x=>u k (c k) x*u k (d k) x
  let P:=fun x z:E=>(χ x*u s (c s) x*u s (d s) x)*(ψ z*u t (c t) z*u t (d t) z)
  have hf(k:S):Integrable (f k) μ:=(Lp.memLp (u k (c k))).integrable_mul (Lp.memLp (u k (d k)))
  have hP:Integrable (fun p:E×E=>P p.1 p.2) (μ.prod μ):=
    (london_tensor_weighted_orbit_integrable μ (u s (c s)) (u s (d s)) χ hχ hC hχB).mul_prod
      (london_tensor_weighted_orbit_integrable μ (u t (c t)) (u t (d t)) ψ hψ hD hψB)
  have H:=actual_london_pair_integral_factor μ f hf P hP s t hst
  have he:(fun x:S→E=>χ (x s)*ψ (x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k)))=
    londonPairOrbitalProduct f P s t:=by
    funext x
    unfold londonPairOrbitalProduct P
    rw [mul_assoc,←Finset.prod_mul_distrib]
    change χ (x s)*ψ (x t)*(∏k:S,f k (x k))=_
    have hs:s∈(Finset.univ:Finset S):=Finset.mem_univ _
    have ht:t∈(Finset.univ:Finset S).erase s:=Finset.mem_erase.mpr ⟨Ne.symm hst,Finset.mem_univ _⟩
    rw [←Finset.mul_prod_erase _ _ hs,←Finset.mul_prod_erase _ _ ht]
    unfold f
    ring
  rw [he]
  refine ⟨H.1,?_⟩
  rw [H.2]
  unfold P londonPhysicalCoordinateMatrix londonTensorSpectators
  rw [integral_prod_mul (fun x:E=>χ x*u s (c s) x*u s (d s) x) (fun x:E=>ψ x*u t (c t) x*u t (d t) x),←london_physical_coordinate_pairing μ (u s (c s)) (u s (d s)) χ hχ hC hχB,
    ←london_physical_coordinate_pairing μ (u t (c t)) (u t (d t)) ψ hψ hD hψB]
  simp_rw [f,london_l2_mass_pairing,hOrtho]

/-- Exact physical L² expectation of the finite tensor dipole
operator, with no abstract matrix-to-wave identification. -/
theorem actual_london_tensor_physical_coordinate_expectation
    (u:(s:S)→J s→Lp ℝ 2 μ)(hOrtho:∀s i j,⟪u s i,u s j⟫_ℝ=if i=j then 1 else 0)
    (s t:S)(hst:s≠t)(χ ψ:E→ℝ)(hχ:Measurable χ)(hψ:Measurable ψ)
    {C D:ℝ}(hC:0≤C)(hD:0≤D)(hχB:∀x,|χ x|≤C)(hψB:∀x,|ψ x|≤D)
    (v:EuclideanSpace ℝ ((s:S)→J s)):
    let X:=londonFiniteTensorSiteOperator J s (londonPhysicalCoordinateMatrix μ (u s) χ hχ hC hχB)
    let Y:=londonFiniteTensorSiteOperator J t (londonPhysicalCoordinateMatrix μ (u t) ψ hψ hD hψB)
    Integrable (fun x:S→E=>χ (x s)*ψ (x t)*(londonTensorProductWave μ J u v x)^2) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,χ (x s)*ψ (x t)*(londonTensorProductWave μ J u v x)^2 ∂Measure.pi (fun _:S=>μ))=⟪v,X (Y v)⟫_ℝ:=by
  intro X Y
  let V:=fun (c d:(k:S)→J k) (x:S→E)=>χ (x s)*ψ (x t)*(∏k:S,u k (c k) (x k))*(∏k:S,u k (d k) (x k))
  have hV(c d:(k:S)→J k):Integrable (V c d) (Measure.pi (fun _:S=>μ)):=
    (actual_london_tensor_coordinate_matrix_integral μ J u hOrtho s t hst χ ψ hχ hψ hC hD hχB hψB c d).1
  have hEq:(fun x:S→E=>χ (x s)*ψ (x t)*(londonTensorProductWave μ J u v x)^2)=
    fun x:S→E=>∑c:((k:S)→J k),∑d:((k:S)→J k),(v c*v d)*V c d x:=by
    funext x
    unfold londonTensorProductWave
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro c _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro d _
    unfold V
    ring
  rw [hEq]
  refine ⟨integrable_finset_sum _ (fun c _=>integrable_finset_sum _ (fun d _=>(hV c d).const_mul _)),?_⟩
  rw [integral_finset_sum _ (fun c _=>integrable_finset_sum _ (fun d _=>(hV c d).const_mul _))]
  simp_rw [integral_finset_sum _ (fun d _=>(hV _ d).const_mul _),integral_const_mul]
  unfold X Y
  rw [actual_london_tensor_two_site_expectation J s t hst]
  apply Finset.sum_congr rfl;intro c _
  apply Finset.sum_congr rfl;intro d _
  rw [(actual_london_tensor_coordinate_matrix_integral μ J u hOrtho s t hst χ ψ hχ hψ hC hD hχB hψB c d).2]
  ring

#print axioms actual_london_tensor_coordinate_matrix_integral
#print axioms actual_london_tensor_physical_coordinate_expectation
end
end LondonLower
