import LondonActualOddDirichletExhaustion
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

/-- The actual energy-completed local odd pair has zero physical L²
support off either prescribed ball. This is a consequence of the
literal zero-Dirichlet core, not an abstract projection assertion. -/
theorem actual_london_odd_dirichlet_zero_exterior (L R:ℝ)(u:LondonOddH μ hDim b)
    (hu:u∈londonOddDirichletSubspace μ hDim b L R):
    ∀ᵐp:E×E ∂μ.prod μ,(L≤‖p.1‖ ∨ R≤‖p.2‖)→(londonEnergyL2Embedding u) p=0:=by
  let J:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
  let C:={p:E×E | L≤‖p.1‖ ∨ R≤‖p.2‖}
  let χ:=C.indicator (fun _ : E×E=>(1:ℝ))
  have hC:MeasurableSet C:=(measurableSet_le measurable_const (continuous_norm.measurable.comp measurable_fst)).union
      (measurableSet_le measurable_const (continuous_norm.measurable.comp measurable_snd))
  have hχ:Measurable χ:=measurable_const.indicator hC
  have hχB:∀x:E×E,|χ x|≤1:=by intro x;by_cases hx:x∈C <;> simp [χ,hx]
  let M:Lp ℝ 2 (μ.prod μ)→L[ℝ] Lp ℝ 2 (μ.prod μ):=londonBoundedScalarCLM (μ.prod μ) χ hχ zero_le_one hχB
  let S:Set (LondonOddH μ hDim b):={v | M (J v)=0}
  have hS:IsClosed S:=isClosed_eq (M.continuous.comp J.continuous) continuous_const
  have HS: ((londonOddDirichletCore μ hDim b L R).map (londonEnergyCompletionEmbed (μ:=μ) (hDim:=hDim) (b:=b)).toLinearMap :Set (LondonOddH μ hDim b))⊆S:=by
    intro v hv
    obtain ⟨f,hf,rfl⟩:=hv
    obtain ⟨a,c,ha,hc,hL,hR⟩:=hf
    change M (J (londonEnergyCompletionEmbed f))=0
    rw [london_energy_l2_embedding_core]
    change londonBoundedScalarL2 (μ.prod μ) χ hχ zero_le_one hχB (londonCoreL2 f)=0
    unfold londonBoundedScalarL2
    apply Lp.ext
    filter_upwards [(london_core_mass_memLp f.core).coeFn_toLp,
      (london_bounded_scalar_multiplier_memLp (μ.prod μ) χ hχ zero_le_one hχB (londonCoreL2 f)).coeFn_toLp,
      Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ.prod μ)] with x hx hy hz
    rw [hy,hz,Pi.zero_apply]
    change χ x•((london_core_mass_memLp f.core).toLp _) x=0
    rw [hx]
    by_cases h:x∈C
    · change L≤‖x.1‖ ∨ R≤‖x.2‖ at h
      rcases h with h|h
      · have H:f.core.val x=0:=hL _ _ (ha.le.trans h)
        rw [H,smul_zero]
      · have H:f.core.val x=0:=hR _ _ (hc.le.trans h)
        rw [H,smul_zero]
    · simp [χ,h]
  have hMu:M (J u)=0:=closure_minimal HS hS hu
  have H:∀ᵐx:E×E ∂μ.prod μ,χ x•(J u) x=0:=by
    have HE:((london_bounded_scalar_multiplier_memLp (μ.prod μ) χ hχ zero_le_one hχB (J u)).toLp _)=0:=hMu
    have HA:=(london_bounded_scalar_multiplier_memLp (μ.prod μ) χ hχ zero_le_one hχB (J u)).coeFn_toLp
    rw [HE] at HA
    filter_upwards [HA,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ.prod μ)] with x hx h0
    exact hx.symm.trans (by simpa using h0)
  filter_upwards [H] with x hx h
  have Hx:x∈C:=h
  simpa [χ,Hx] using hx

#print axioms actual_london_odd_dirichlet_zero_exterior
end
end LondonLower
