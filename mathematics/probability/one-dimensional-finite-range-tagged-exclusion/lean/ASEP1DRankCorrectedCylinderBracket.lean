import ASEP1DRankCorrectedEndpointDriftLimit
import ASEP1DMarkedCylinderIntegralAdapted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem actualRankCorrectedCylinderSquare_history_energy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    (∫a in B,(actualRankCorrectedCylinderMartingale S ρ p hp R F t a)^2∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,(actualRankCorrectedCylinderMartingale S ρ p hp R F s a)^2∂pathLaw S ρ hρ hρ1 p hp)=
      ∫a in B,lineCylinderInterval true S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF) s t a∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  let Q:=∫a in B,lineCylinderInterval true S G s t a∂μ
  obtain ⟨C,hC⟩:=F.2.2.1
  obtain ⟨K,hK⟩:=(lineGeneratorLinear true S hS p hp L hL hZ G).2.2.1
  let U:=((t:ℝ)-(s:ℝ))*(rankCorrectedTaylorConstant S p (lineCylinderWindow R) C+K)
  have hU:0≤U:=mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))
    (add_nonneg (rankCorrectedTaylorConstant_nonneg S p (lineCylinderWindow R) C) ((abs_nonneg _).trans (hK default)))
  have hLim:Tendsto (fun n=>∫a in B,actualRankCorrectedMesh S F s t n a∂μ) atTop (𝓝 Q):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [rankMeshValid_eventually S p hpos s t hst.le,rankMeshWidth_small s t hst.le (ε/(U+1)) (div_pos hε (by positivity))] with n hn hsmall
    have H:=actualRankCorrectedMesh_history_error S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF C hC G rfl K hK s t hst B hB n hn
    rw [Real.dist_eq]
    apply H.trans_lt
    have he:((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)=(t:ℝ)-(s:ℝ):=by
      have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
      simpa [NNReal.coe_sub hst.le] using H
    have he':((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)^2*(rankCorrectedTaylorConstant S p (lineCylinderWindow R) C+K)=U*(rankMeshWidth s t n:ℝ):=by unfold U;rw [←he];ring
    rw [he']
    have he'' := (lt_div_iff₀ (by positivity:0<U+1)).mp hsmall
    nlinarith [(rankMeshWidth s t n).2]
  have hD:=actualRankCorrectedEndpointMesh_integral_difference S hS ρ hρ hρ1 p hp hpos F s t hst B
  have hE:=hD.add hLim
  have hM:=actualRankCorrectedEndpointMesh_energy_limit S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF s t hst B
    (MeasurableSpace.measurableSet_generateFrom hB)
  have hE':Tendsto (fun n=>∫a in B,actualRankCorrectedEndpointMesh S F s t n a∂μ) atTop (𝓝 Q):=by
    change Tendsto _ atTop (𝓝 (0+Q)) at hE
    rw [zero_add] at hE
    exact hE.congr (fun n=>by ring)
  exact tendsto_nhds_unique hM hE'
theorem actualRankCorrectedCylinderSquare_natural_energy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,(actualRankCorrectedCylinderMartingale S ρ p hp R F t a)^2∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,(actualRankCorrectedCylinderMartingale S ρ p hp R F s a)^2∂pathLaw S ρ hρ hρ1 p hp)=
      ∫a in B,lineCylinderInterval true S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF) s t a∂pathLaw S ρ hρ hρ1 p hp:=by
  rcases eq_or_lt_of_le hst with rfl|hst
  · simp [lineCylinderInterval]
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  let f:=fun a=>M t a^2-M s a^2-lineCylinderInterval true S G s t a
  have hL2:=actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos R F
  have hI(v:NNReal):Integrable (fun a=>M v a^2) μ:=(memLp_two_iff_integrable_sq (hL2 v).aestronglyMeasurable).mp (hL2 v)
  have hJ:=lineCylinderInterval_integrable true S ρ hρ hρ1 p hp G s t hst.le
  have hDiff:Integrable (fun a=>M t a^2-M s a^2) μ:=(hI t).sub (hI s)
  have hF':Integrable f μ:=hDiff.sub hJ
  have h0:∀B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s,(∫a in B,f a∂μ)=0:=by
    intro B hB
    change (∫a in B,M t a^2-M s a^2-lineCylinderInterval true S G s t a∂μ)=0
    rw [integral_sub hDiff.integrableOn hJ.integrableOn,integral_sub (hI t).integrableOn (hI s).integrableOn]
    exact sub_eq_zero.mpr (actualRankCorrectedCylinderSquare_history_energy S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF s t hst B hB)
  have H0:(∫a,f a∂μ)=0:=by simpa only [Measure.restrict_univ] using h0 univ (asepFiniteRangeMarkedPastEventsUniv _ s)
  have H:(∫a in B,f a∂μ)=0:=by
    apply @MeasurableSpace.induction_on_inter (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) (fun B _=>(∫a in B,f a∂μ)=0)
      (asepFiniteRangeMarkedPastEvents (embeddedSupport S) s) rfl (asepFiniteRangeMarkedPastEventsPiSystem _ s) _ _ _ _ B hB
    · simp
    · exact h0
    · intro B hB H
      have hM:MeasurableSet B:=asepFiniteRangeMarkedNaturalPastLE _ s B hB
      have E:=integral_add_compl hM hF'
      rw [H,zero_add,H0] at E
      exact E
    · intro C hC hM H
      rw [integral_iUnion (fun j=>asepFiniteRangeMarkedNaturalPastLE _ s _ (hM j)) hC hF'.integrableOn]
      calc
        _=∑'j:ℕ,(0:ℝ):=tsum_congr H
        _=0:=tsum_zero
  change (∫a in B,M t a^2-M s a^2-lineCylinderInterval true S G s t a∂μ)=0 at H
  rw [integral_sub hDiff.integrableOn hJ.integrableOn,integral_sub (hI t).integrableOn (hI s).integrableOn] at H
  exact sub_eq_zero.mp H
#print axioms actualRankCorrectedCylinderSquare_history_energy
#print axioms actualRankCorrectedCylinderSquare_natural_energy
end
end ASEP1D
