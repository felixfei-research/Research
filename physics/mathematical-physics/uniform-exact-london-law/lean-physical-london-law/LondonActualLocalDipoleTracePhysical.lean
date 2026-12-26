import LondonActualLocalGalerkinTrace
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

/-- Literal physical dipole coefficient in the actual local-energy
Galerkin mode, with the inverse-cube separation factor. -/
def londonPhysicalLocalDipoleCoeff (e:E)(u v:LondonAtomicH1Graph μ)(r:ℝ)(z:LondonOddH μ hDim b):ℝ:=
  r⁻¹^3*(∫p:E×E,londonLocalPairDipoleSource μ e u v p*(londonEnergyL2Embedding z) p ∂μ.prod μ)

lemma london_physical_local_dipole_coeff_pairing (e:E)(u v:LondonAtomicH1Graph μ)(r:ℝ)
    (hD:MemLp (londonLocalPairDipoleSource μ e u v) 2 (μ.prod μ))(z:LondonOddH μ hDim b):
    londonPhysicalLocalDipoleCoeff μ hDim b e u v r z=
      r⁻¹^3*⟪hD.toLp (londonLocalPairDipoleSource μ e u v),londonEnergyL2Embedding z⟫_ℝ:=by
  unfold londonPhysicalLocalDipoleCoeff
  congr 1
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hD.coeFn_toLp] with p hp
  rw [RCLike.inner_apply,RCLike.conj_to_real,hp,mul_comm]

/-- Exact physical local Galerkin dipole trace upper bound at the
London inverse-sixth power. The actual source and response are those
constructed from the localized neutral Dirichlet orbitals; no abstract
coefficient approximation is substituted. -/
theorem actual_london_local_dipole_trace_physical
    (L R:ℝ)(W:E×E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hS:δ<1/4)(hB:∀p,|W p|≤δ)
    (e:E)(he:‖e‖=1)(u v:LondonAtomicH1Graph μ)
    (hD:MemLp (londonLocalPairDipoleSource μ e u v) 2 (μ.prod μ))
    (x:LondonOddH μ hDim b)(hx:x∈londonOddDirichletSubspace μ hDim b L R)
    (hEq:∀z:LondonOddH μ hDim b,z∈londonOddDirichletSubspace μ hDim b L R→
      ⟪x,z⟫_ℝ-(∫p:E×E,W p*(londonEnergyL2Embedding x) p*(londonEnergyL2Embedding z) p ∂μ.prod μ)=
        ⟪hD.toLp (londonLocalPairDipoleSource μ e u v),londonEnergyL2Embedding z⟫_ℝ)
    {ε:ℝ}(hResp:⟪hD.toLp (londonLocalPairDipoleSource μ e u v),londonEnergyL2Embedding x⟫_ℝ≤
      londonActualCanonicalC6 μ hDim b e he+ε)
    (z:J→LondonOddH μ hDim b)(hz:∀j,z j∈londonOddDirichletSubspace μ hDim b L R)
    (a:J→ℝ)(ha:∀j,0<a j)
    (hOrth:∀j k,londonOddShiftedForm μ hDim b W hW hδ hB (z j) (z k)=if j=k then a j else 0)
    (r:ℝ):
    (∑j,(londonPhysicalLocalDipoleCoeff μ hDim b e u v r (z j))^2/a j)≤
      (londonActualCanonicalC6 μ hDim b e he+ε)*(r^6)⁻¹:=by
  let y:=hD.toLp (londonLocalPairDipoleSource μ e u v)
  have H:=actual_london_local_galerkin_trace μ hDim b L R W hW hδ hS hB y x hx hEq z hz a ha hOrth
  have H':(∑j,⟪y,londonEnergyL2Embedding (z j)⟫_ℝ^2/a j)≤londonActualCanonicalC6 μ hDim b e he+ε:=H.trans hResp
  have hR:0≤(r^6)⁻¹:=inv_nonneg.mpr (by positivity)
  have HH:=mul_le_mul_of_nonneg_left H' hR
  have hId:(r⁻¹^3)^2=(r^6)⁻¹:=by rw [←pow_mul,inv_pow]
  simp_rw [london_physical_local_dipole_coeff_pairing μ hDim b e u v r hD,mul_pow,hId]
  have hSum:(∑j,(r^6)⁻¹*⟪y,londonEnergyL2Embedding (z j)⟫_ℝ^2/a j)=
      (r^6)⁻¹*(∑j,⟪y,londonEnergyL2Embedding (z j)⟫_ℝ^2/a j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑j,(r^6)⁻¹*⟪y,londonEnergyL2Embedding (z j)⟫_ℝ^2/a j)≤_
  rw [hSum]
  simpa [mul_comm] using HH

#print axioms actual_london_local_dipole_trace_physical
end
end LondonLower
