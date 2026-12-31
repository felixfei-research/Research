import SemidiskActualRotatedGreen
import SemidiskActualTangentAE
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem physical_blowup_test_bound {U:Point→ℝ} {C:NNReal} (hU:LipschitzWith C U)
    (h0:U 0=0) {φ:Point→ℝ} (hφ:Continuous φ) (hc:HasCompactSupport φ) {r:ℝ} (hr:0<r) :
    |∫ p,physicalBlowup U r p*φ p|≤∫ p,(C:ℝ)*‖p‖*|φ p| := by
  have hB(p:Point):|physicalBlowup U r p|≤(C:ℝ)*‖p‖:=by
    have H:=(physicalBlowup_lipschitz hU hr).dist_le_mul p 0
    simpa [physicalBlowup,h0,Real.dist_eq,dist_zero_right,abs_div] using H
  have hI:Integrable (fun p=>physicalBlowup U r p*φ p):=
    ((physicalBlowup_lipschitz hU hr).continuous.mul hφ).integrable_of_hasCompactSupport hc.mul_left
  have hJ:Integrable (fun p:Point=>(C:ℝ)*‖p‖*|φ p|):=
    ((continuous_const.mul continuous_norm).mul hφ.abs).integrable_of_hasCompactSupport hc.abs.mul_left
  calc
    |∫ p,physicalBlowup U r p*φ p|≤∫ p,|physicalBlowup U r p*φ p|:=by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p=>physicalBlowup U r p*φ p)
    _≤_:=integral_mono hI.abs hJ (fun p=>by rw [abs_mul];exact mul_le_mul_of_nonneg_right (hB p) (abs_nonneg _))

theorem physical_blowup_lower_term {U:Point→ℝ} {C:NNReal} (hU:LipschitzWith C U)
    (h0:U 0=0) {φ:Point→ℝ} (hφ:Continuous φ) (hc:HasCompactSupport φ) (lam:ℝ) :
    Tendsto (fun r:ℝ=>r^2*lam*(∫ p,physicalBlowup U r p*φ p)) (𝓝[>] 0) (𝓝 0) := by
  let M:=∫ p,(C:ℝ)*‖p‖*|φ p|
  apply squeeze_zero_norm' (a:=fun r:ℝ=>r^2 * |lam| * M)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr':0<r:=hr
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hr']
    exact mul_le_mul_of_nonneg_left (physical_blowup_test_bound hU h0 hφ hc hr') (by positivity)
  · have H:Tendsto (fun r:ℝ=>r^2) (𝓝[>] 0) (𝓝 ((0:ℝ)^2)):=(continuous_pow 2).continuousAt.continuousWithinAt
    simpa using (H.mul tendsto_const_nhds).mul (b:=M) tendsto_const_nhds

theorem actual_flat_tangent {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn':n∈UnitNormals)
    (hs:∀ z∈Ω,0≤(spatialToLocal o n z).2)
    (hT:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•spatialToLocal o n q) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r)
        (𝓝[>] 0) (𝓝 (actualNormalFlux ho hb hn hconv u hu o*(∫ x:ℝ,φ (x,0))))) :
    ∀ ε>0,∀ᶠ r:ℝ in 𝓝[>] 0,∀ θ∈Ioo (0:ℝ) Real.pi,
      |chartFunction (interiorRep u) o n (r*Real.cos θ,r*Real.sin θ)/r-
        actualNormalFlux ho hb hn hconv u hu o*Real.sin θ|≤ε := by
  let Q:=chartFunction (interiorRep u) o n
  obtain ⟨⟨C,hC⟩,hZ⟩:=physical_rotated_halfplane ho hb hn hconv u hu o n hn' hs
  apply actual_flat_limit hC hZ
  intro φ hφ hc
  have h0:Q 0=0:=hZ 0 le_rfl
  have H:=hT φ hφ hc
  have hLower:=physical_blowup_lower_term hC h0 hφ.continuous hc (firstLambda Ω)
  have H':Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•spatialToLocal o n q) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r-
      r^2*firstLambda Ω*(∫ p,physicalBlowup Q r p*φ p)) (𝓝[>] 0)
       (𝓝 (actualNormalFlux ho hb hn hconv u hu o*(∫ x:ℝ,φ (x,0)) - 0)):=H.sub hLower
  rw [sub_zero] at H'
  refine H'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr':0<r:=hr
  rw [actual_rotated_green ho hb hn hconv u hu o n hn' hφ hc hr']
  change (∫ p,physicalBlowup Q r p*(planarLaplacian φ p+(r^2*firstLambda Ω)*φ p)) - _ = _
  have hA:Integrable (fun p=>physicalBlowup Q r p*planarLaplacian φ p):=
    ((physicalBlowup_lipschitz hC hr').continuous.mul (lap_continuous hφ)).integrable_of_hasCompactSupport (lap_compact hc).mul_left
  have hB:Integrable (fun p=>physicalBlowup Q r p*φ p):=
    ((physicalBlowup_lipschitz hC hr').continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp_rw [mul_add,show ∀ p,physicalBlowup Q r p*(r^2*firstLambda Ω*φ p)=
      (r^2*firstLambda Ω)*(physicalBlowup Q r p*φ p) by intro p;ring]
  rw [integral_add hA (hB.const_mul _),integral_const_mul]
  ring

#print axioms physical_blowup_test_bound
#print axioms physical_blowup_lower_term
#print axioms actual_flat_tangent
end SemidiskPhysical
