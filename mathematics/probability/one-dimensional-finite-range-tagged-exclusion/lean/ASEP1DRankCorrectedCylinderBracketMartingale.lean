import ASEP1DRankCorrectedCylinderBracket
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem actualRankCorrectedCylinderBracket_martingale (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp)
      (fun t a=>(actualRankCorrectedCylinderMartingale S ρ p hp R F t a)^2-
        markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF) t a):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  let A:=markedLineCylinderAdaptedIntegral S G
  have hL2:=actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos R F
  have hM:=actualRankCorrectedCylinderMartingale_natural S hS ρ hρ hρ1 p hp hpos R F
  have hI:∀t,Integrable (fun a=>(M t a)^2) μ:=fun t=>(memLp_two_iff_integrable_sq (hL2 t).aestronglyMeasurable).mp (hL2 t)
  have hA:∀t,Integrable (A t) μ:=by
    intro t
    apply (lineCylinderInterval_integrable true S ρ hρ hρ1 p hp G 0 t (zero_le _)).congr
    filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G] with a ha
    exact (ha t).symm
  refine ⟨fun t=>(hM.1 t).pow 2 |>.sub (markedLineCylinderAdaptedIntegral_adapted S G t),fun t=>(hI t).sub (hA t),?_⟩
  intro s t hst B hB
  have H:=actualRankCorrectedCylinderSquare_natural_energy S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF s t hst B hB
  have he:(fun a=>A t a-A s a)=ᵐ[μ] (fun a=>lineCylinderInterval true S G s t a):=by
    filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G] with a ha
    unfold A
    rw [ha t,ha s]
    linarith [lineCylinderInterval_add true S G 0 s t a]
  have hE:=integral_congr_ae (ae_restrict_of_ae (s:=B) he)
  rw [integral_sub (hA t).integrableOn (hA s).integrableOn] at hE
  change (∫a in B,M t a^2-A t a∂μ)=(∫a in B,M s a^2-A s a∂μ)
  rw [integral_sub (hI t).integrableOn (hA t).integrableOn,integral_sub (hI s).integrableOn (hA s).integrableOn]
  linarith
theorem actualRankCorrectedCylinderBracket_path (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      let A:=fun t=>markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF) t a
      A 0=0∧Continuous A∧Monotone A:=by
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  obtain ⟨C,hC⟩:=G.2.2.1
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G] with a ha
  let A:=fun t=>lineCylinderInterval true S G 0 t a
  have he:(fun t=>markedLineCylinderAdaptedIntegral S G t a)=A:=funext ha
  change (markedLineCylinderAdaptedIntegral S G 0 a=0)∧Continuous (fun t=>markedLineCylinderAdaptedIntegral S G t a)∧Monotone (fun t=>markedLineCylinderAdaptedIntegral S G t a)
  rw [ha 0,he]
  refine ⟨by simp [lineCylinderInterval],?_,?_⟩
  · have HL:LipschitzWith ⟨C,hC0⟩ A:=by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.dist_eq,NNReal.dist_eq]
      change |A s-A t|≤C*|(s:ℝ)-(t:ℝ)|
      have H:=lineCylinderInterval_add true S G 0 t s a
      have hE:A s-A t=lineCylinderInterval true S G t s a:=by unfold A;linarith
      rw [hE]
      exact lineCylinderInterval_bound true S G C hC t s a
    exact HL.continuous
  · intro s t hst
    have H:=lineCylinderInterval_add true S G 0 s t a
    have hN:0≤lineCylinderInterval true S G s t a:=by
      unfold lineCylinderInterval
      apply intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst)
      intro v hv
      change 0≤rankCorrectedLineCoefficient S p R L F.1 (lineObserved true S a v.toNNReal)
      unfold rankCorrectedLineCoefficient
      exact Finset.sum_nonneg (fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun _ _=>sq_nonneg _))
    unfold A;linarith
#print axioms actualRankCorrectedCylinderBracket_martingale
#print axioms actualRankCorrectedCylinderBracket_path
end
end ASEP1D
