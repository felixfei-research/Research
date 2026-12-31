import SemidiskActualRoofTangent
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem spatialToLocal_zero_smul (n p:Point) (r:ℝ) :
    spatialToLocal 0 n (r•p)=r•spatialToLocal 0 n p := by
  ext <;> simp [spatialToLocal,smul_eq_mul] <;> ring

theorem spatialToLocal_center (o n p:Point) :
    spatialToLocal 0 n (p-o)=spatialToLocal o n p := by
  ext <;> simp [spatialToLocal]

theorem spatialToLocal_test_compact {φ:Point→ℝ} (hc:HasCompactSupport φ)
    {n:Point} (hn:n∈UnitNormals) :
    HasCompactSupport (φ ∘ spatialToLocal 0 n) := by
  have H:IsCompact (localToSpatial 0 n '' tsupport φ):=hc.image (by unfold localToSpatial;fun_prop)
  apply H.of_isClosed_subset isClosed_closure
  apply closure_minimal _ H.isClosed
  intro q hq
  exact ⟨spatialToLocal 0 n q,subset_tsupport φ hq,from_to_spatial_inverse 0 n q hn⟩

theorem roof_rotated_velocity {Ω:Set Point} (P:PhysicalDiameterChart Ω) (m:ℝ) :
    let v:=roofVelocity P m
    let n:=roofNormal P m
    let s:=(spatialToLocal 0 n v).1
    spatialToLocal 0 n v=(s,0) ∧ |s|=P.D*graphSpeed m := by
  let v:=roofVelocity P m
  let n:=roofNormal P m
  let s:=(spatialToLocal 0 n v).1
  have hn: n.1^2+n.2^2=1:=roof_normal_unit P m
  have hv:v.1^2+v.2^2=(P.D*graphSpeed m)^2:=roof_velocity_length P m
  have hdot:n.1*v.1+n.2*v.2=0:=roof_normal_velocity_orthogonal P m
  have hy:(spatialToLocal 0 n v).2=0:=by simpa [spatialToLocal] using hdot
  have hx:s=n.2*v.1-n.1*v.2:=by simp [s,spatialToLocal]
  refine ⟨Prod.ext rfl hy,?_⟩
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg P.positive.le (graphSpeed_pos m).le)).mp
  rw [sq_abs]
  change s^2=_
  rw [hx]
  calc
    _=(n.1^2+n.2^2)*(v.1^2+v.2^2)-(n.1*v.1+n.2*v.2)^2:=by ring
    _=_:=by rw [hn,hv,hdot];ring

theorem actual_roof_rotated_tangent {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    ∀ᵐ t ∂(volume:Measure ℝ),t∈Ioo e (1-e)→
      let o:=coordLinear (actualRoofCurve P e t)
      let m:=deriv P.body.roof t
      let n:=roofNormal P m
      n∈UnitNormals ∧ (∀ z∈Ω,0≤(spatialToLocal o n z).2) ∧
      ∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•spatialToLocal o n q) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r)
        (𝓝[>] 0) (𝓝 (actualNormalFlux ho hb hn hconv u hu o*(∫ x:ℝ,φ (x,0)))) := by
  filter_upwards [actual_roof_tangent_measure ho hb hn hconv u hu P he,actual_roof_deriv_ae P he] with t ht hd hti
  let o:=coordLinear (actualRoofCurve P e t)
  let m:=deriv P.body.roof t
  let n:=roofNormal P m
  let v:=roofVelocity P m
  let g:=actualNormalFlux ho hb hn hconv u hu o
  let s:=(spatialToLocal 0 n v).1
  have hn:n∈UnitNormals:=roof_normal_unit P m
  obtain ⟨hv,hs⟩:=roof_rotated_velocity P m
  change spatialToLocal 0 n v=(s,0) at hv
  change |s|=P.D*graphSpeed m at hs
  have hs0:s≠0:=abs_pos.mp (hs ▸ mul_pos P.positive (graphSpeed_pos m))
  refine ⟨hn,roof_normal_support P he hti (hd hti),?_⟩
  intro φ hφ hc
  let ψ:=φ ∘ spatialToLocal 0 n
  have hψ:ContDiff ℝ ∞ ψ:=hφ.comp (by unfold spatialToLocal;fun_prop)
  have hpc:=spatialToLocal_test_compact hc hn
  have H:=ht hti ψ hψ hpc
  have hLine:(∫ x:ℝ,ψ (x•v))=|s|⁻¹*(∫ x:ℝ,φ (x,0)) := by
    have He:(fun x:ℝ=>ψ (x•v))=(fun x=>φ (s*x,0)):=by
      funext x
      change φ (spatialToLocal 0 n (x•v))=φ (s*x,0)
      rw [spatialToLocal_zero_smul,hv]
      congr 1
      ext <;> simp [smul_eq_mul,mul_comm]
    rw [He]
    simpa only [abs_inv,smul_eq_mul] using Measure.integral_comp_mul_left (fun x=>φ (x,0)) s
  change Tendsto _ _ (𝓝 (P.D*graphSpeed m*g*(∫ x:ℝ,ψ (x•v)))) at H
  rw [hLine,←hs] at H
  have hE: |s| * g * (|s|⁻¹ * (∫ x:ℝ,φ (x,0))) = g*(∫ x:ℝ,φ (x,0)) := by field_simp [abs_ne_zero.mpr hs0]
  rw [hE] at H
  apply H.congr
  intro r
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  change φ (spatialToLocal 0 n (r⁻¹•(q-o)))=φ (r⁻¹•spatialToLocal o n q)
  rw [spatialToLocal_zero_smul,spatialToLocal_center]

#print axioms spatialToLocal_test_compact
#print axioms roof_rotated_velocity
#print axioms actual_roof_rotated_tangent
end SemidiskPhysical
