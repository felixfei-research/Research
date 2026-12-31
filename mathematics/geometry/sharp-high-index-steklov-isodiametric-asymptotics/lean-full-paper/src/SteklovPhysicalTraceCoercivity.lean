import SteklovUniformRadialConstants

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

def steklovSmoothMass (K : DiameterAlignedBody) (u : Plane→ℝ) : ℝ≥0∞ :=
  ∫⁻ z in interior K.carrier,steklovMassDensity u z
def steklovSmoothEnergy (K : DiameterAlignedBody) (u : Plane→ℝ) : ℝ≥0∞ :=
  ∫⁻ z in interior K.carrier,steklovEnergyDensity u z
def steklovSmoothTrace (K : DiameterAlignedBody) (u : Plane→ℝ) : ℝ≥0∞ :=
  ∫⁻ z in frontier K.carrier,steklovMassDensity u z ∂Measure.hausdorffMeasure 1

theorem steklov_physical_smooth_trace_bound (K : DiameterAlignedBody) :
    ∃ m M : ℝ,∃ C : ℝ≥0,0<m ∧ 0<M ∧ ∀ (u : Plane→ℝ), ContDiff ℝ 1 u →
      ∀ δ : ℝ,0<δ→δ≤1/2 →
      ENNReal.ofReal (δ*m^2)*steklovSmoothTrace K u ≤
        4*(C:ℝ≥0∞)*(ENNReal.ofReal 4*steklovSmoothMass K u+
          ENNReal.ofReal (4*δ^2*M^2)*steklovSmoothEnergy K u) := by
  obtain ⟨c,hc⟩:=K.solid
  obtain ⟨m,M,hm,hR⟩:=steklov_uniform_radius K hc
  obtain ⟨C,hC⟩:=steklov_uniform_boundary_chart_upper K hc
  have hM : 0<M := hm.trans_le ((hR 0 0 (by norm_num)).1.trans (hR 0 0 (by norm_num)).2)
  refine ⟨m,M,C,hm,hM,fun u hu δ hδ hδ2=>?_⟩
  let a:=ENNReal.ofReal (δ*m^2)
  let b:=ENNReal.ofReal 4
  let d:=ENNReal.ofReal (4*δ^2*M^2)
  let P (i : Fin 4):=∫⁻ z in steklovRadialChart K c i '' Icc (-1:ℝ) 1,steklovMassDensity u z ∂Measure.hausdorffMeasure 1
  let T (i : Fin 4):=∫⁻ t in Icc (-1:ℝ) 1,steklovMassDensity u (steklovRadialChart K c i t)
  have H (i : Fin 4) : a*P i≤(C:ℝ≥0∞)*(b*steklovSmoothMass K u+d*steklovSmoothEnergy K u) := by
    have H₁:=hC i _ (steklov_massDensity_measurable hu)
    have H₂:=steklov_radial_trace_integrated K hc i hu hm (hR i) hδ hδ2
    have H₃ : a*T i≤b*steklovSmoothMass K u+d*steklovSmoothEnergy K u := H₂.trans (by
      unfold steklovSmoothMass steklovSmoothEnergy
      dsimp [b,d]
      gcongr <;> exact steklov_physical_sector_inside K hc i)
    calc
      _ ≤ a*((C:ℝ≥0∞)*T i):=mul_le_mul_left' H₁ _
      _ = (C:ℝ≥0∞)*(a*T i):=by rw [mul_left_comm]
      _ ≤ _:=mul_le_mul_left' H₃ _
  have Hcov : steklovSmoothTrace K u≤∑ i,P i:=steklov_boundary_charts_cover_integral K hc _
  calc
    _ ≤ a*∑ i,P i:=mul_le_mul_left' Hcov _
    _ = ∑ i,a*P i:=Finset.mul_sum _ _ _
    _ ≤ ∑ _i:Fin 4,(C:ℝ≥0∞)*(b*steklovSmoothMass K u+d*steklovSmoothEnergy K u):=
      Finset.sum_le_sum (fun i _=>H i)
    _ = _:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc,b,d]

theorem steklov_physical_smooth_coercivity (K : DiameterAlignedBody) :
    ∃ M : ℝ,∃ D : ℝ≥0,0<M ∧ ∀ (u : Plane→ℝ),ContDiff ℝ 1 u →
      steklovSmoothMass K u≤4*(ENNReal.ofReal (M^2)*(D:ℝ≥0∞)*steklovSmoothTrace K u+
        ENNReal.ofReal (2*M^2)*steklovSmoothEnergy K u) := by
  obtain ⟨c,hc⟩:=K.solid
  obtain ⟨m,M,hm,hR⟩:=steklov_uniform_radius K hc
  obtain ⟨D,hD⟩:=steklov_uniform_boundary_chart_lower K hc
  have hM : 0<M := hm.trans_le ((hR 0 0 (by norm_num)).1.trans (hR 0 0 (by norm_num)).2)
  refine ⟨M,D,hM,fun u hu=>?_⟩
  let a:=ENNReal.ofReal (M^2)
  let b:=ENNReal.ofReal (2*M^2)
  let P (i : Fin 4):=∫⁻ z in steklovPhysicalSector K c i,steklovMassDensity u z
  let T (i : Fin 4):=∫⁻ t in Icc (-1:ℝ) 1,steklovMassDensity u (steklovRadialChart K c i t)
  have HT (i : Fin 4) : T i≤(D:ℝ≥0∞)*steklovSmoothTrace K u := by
    apply (hD i _ (steklov_massDensity_measurable hu)).trans
    gcongr
    unfold steklovSmoothTrace
    exact lintegral_mono_set (by rintro z ⟨t,ht,rfl⟩; exact steklov_radial_chart_mem K hc i t)
  have H (i : Fin 4) : P i≤a*(D:ℝ≥0∞)*steklovSmoothTrace K u+b*steklovSmoothEnergy K u := by
    have H₁:=steklov_radial_coercive_integrated K hc i hu (fun t ht=>(hR i t ht).2)
    calc
      _ ≤ a*T i+b*(∫⁻ z in steklovPhysicalSector K c i,steklovEnergyDensity u z):=H₁
      _ ≤ a*((D:ℝ≥0∞)*steklovSmoothTrace K u)+b*steklovSmoothEnergy K u := by
        gcongr
        · exact HT i
        · exact lintegral_mono_set (steklov_physical_sector_inside K hc i)
      _ = _:=by rw [mul_assoc]
  calc
    _ ≤ ∑ i,P i:=steklov_bulk_sectors_cover_integral K hc _
    _ ≤ ∑ _i:Fin 4,(a*(D:ℝ≥0∞)*steklovSmoothTrace K u+b*steklovSmoothEnergy K u) :=
      Finset.sum_le_sum (fun i _=>H i)
    _ = _:=by simp [Finset.sum_const,nsmul_eq_mul,a,b,mul_add]

#print axioms steklov_physical_smooth_trace_bound
#print axioms steklov_physical_smooth_coercivity
end SharpSteklov
