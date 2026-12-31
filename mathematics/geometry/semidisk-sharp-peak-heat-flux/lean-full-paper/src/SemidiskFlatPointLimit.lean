import SemidiskActualFlatTangent
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical
theorem actual_tangent_green_limit {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn':n∈UnitNormals)
    (hs:∀ z∈Ω,0≤(spatialToLocal o n z).2)
    (hT:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•spatialToLocal o n q) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r)
        (𝓝[>] 0) (𝓝 (actualNormalFlux ho hb hn hconv u hu o*(∫ x:ℝ,φ (x,0))))) :
    ∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>∫ p,physicalBlowup (chartFunction (interiorRep u) o n) r p*planarLaplacian φ p)
        (𝓝[>] 0) (𝓝 (actualNormalFlux ho hb hn hconv u hu o*(∫ x:ℝ,φ (x,0)))) := by
  let Q:=chartFunction (interiorRep u) o n
  obtain ⟨⟨C,hC⟩,hZ⟩:=physical_rotated_halfplane ho hb hn hconv u hu o n hn' hs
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


theorem actual_flat_point_limit {U:Point→ℝ} {C:NNReal} (hU:LipschitzWith C U)
    (hZ:∀ p:Point,p.2≤0→U p=0) (g:ℝ)
    (hGreen:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>∫ p,physicalBlowup U r p*planarLaplacian φ p) (𝓝[>] 0)
        (𝓝 (g*(∫ x:ℝ,φ (x,0))))) (p:Point):
    Tendsto (fun r:ℝ=>physicalBlowup U r p) (𝓝[>] 0) (𝓝 (g*max p.2 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra H
  have Hf:∃ᶠ r:ℝ in 𝓝[>] 0,¬dist (physicalBlowup U r p) (g*max p.2 0)<ε:=not_eventually.mp H
  have Hf':∃ᶠ r:ℝ in 𝓝[>] 0,0<r ∧ ¬dist (physicalBlowup U r p) (g*max p.2 0)<ε:=
    (Hf.and_eventually self_mem_nhdsWithin).mono (fun r hr=>⟨hr.2,hr.1⟩)
  obtain ⟨r,hr,hbad⟩:=frequently_iff_seq_forall.mp Hf'
  obtain ⟨s,hs,hLim⟩:=actual_blowup_cluster hU hZ g hGreen r hr (fun n=>(hbad n).1)
  have Hs:=Metric.tendstoUniformlyOn_iff.mp (hLim {p} isCompact_singleton) ε hε
  obtain ⟨m,hm⟩:=Hs.exists
  exact (hbad (s m)).2 (by rw [dist_comm];exact hm p (mem_singleton p))

#print axioms actual_tangent_green_limit
#print axioms actual_flat_point_limit
end SemidiskPhysical
