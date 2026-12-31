import SemidiskGlobalTangentCover
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

def ActualTangentDatum (Ω:Set Point) (μ:Measure Point) (g:Point→ℝ) (o:Point):Prop :=
  ∃ n∈UnitNormals,(∀ z∈Ω,0≤(spatialToLocal o n z).2) ∧
    ∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>(∫ q,φ (r⁻¹•spatialToLocal o n q) ∂μ)/r)
        (𝓝[>] 0) (𝓝 (g o*(∫ x:ℝ,φ (x,0))))

theorem actual_roof_tangent_ae_patch {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    ∀ᵐ z ∂(Measure.hausdorffMeasure 1).restrict (actualRoofCurve P e '' roofTrim e),
      ActualTangentDatum Ω (greenBoundaryMeasure ho hb hn hconv u hu)
        (actualNormalFlux ho hb hn hconv u hu) (euclideanCoordinates z) := by
  let γ:=actualRoofCurve P e
  let χ:=actualRoofAbscissa P
  let I:=roofTrim e
  let σ:=(Measure.hausdorffMeasure 1).restrict (γ '' I)
  let ρ:=curveSurfacePullback γ χ I
  have H:=curveSurfacePullback_upper (I:=I) isCompact_Icc (roofCurve_lip P he)
    (roofAbscissa_measurable P) (fun x hx=>roofCurve_inv P hx)
  have hAC:ρ≪volume:=
    (Measure.absolutelyContinuous_of_le_smul H).trans Measure.restrict_le_self.absolutelyContinuous
  have hT:=hAC.ae_le (actual_roof_rotated_tangent ho hb hn hconv u hu P he)
  have hEnds:∀ᵐ t ∂ρ,t≠e ∧ t≠1-e:=hAC.ae_le (by
      have h1:∀ᵐ t:ℝ ∂volume,t≠e:=by rw [ae_iff];simp
      have h2:∀ᵐ t:ℝ ∂volume,t≠1-e:=by rw [ae_iff];simp
      filter_upwards [h1,h2] with t ht h't
      exact ⟨ht,h't⟩)
  have hT':∀ᵐ z ∂σ,_:=ae_of_ae_map (roofAbscissa_measurable P).aemeasurable hT
  have hE':∀ᵐ z ∂σ,_:=ae_of_ae_map (roofAbscissa_measurable P).aemeasurable hEnds
  have hM:MeasurableSet (γ '' I):=(isCompact_Icc.image_of_continuousOn (roofCurve_lip P he).continuousOn).measurableSet
  filter_upwards [hT',hE',ae_restrict_mem hM] with z hz hEnds hzIn
  obtain ⟨t,ht,rfl⟩:=hzIn
  change (χ (γ t)≠e ∧ χ (γ t)≠1-e) at hEnds
  have hinv:χ (γ t)=t:=roofCurve_inv P ht
  rw [hinv] at hEnds
  have hti:t∈Ioo e (1-e):=⟨lt_of_le_of_ne ht.1 (Ne.symm hEnds.1),lt_of_le_of_ne ht.2 hEnds.2⟩
  rw [roofCurve_inv P ht] at hz
  have Ht:=hz hti
  exact ⟨roofNormal P (deriv P.body.roof t),Ht⟩

#print axioms actual_roof_tangent_ae_patch
end SemidiskPhysical
