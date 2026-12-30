import ASEP1DRankCylinderBracketL1LLN
import ASEP1DRankCompletedBracketLLNGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCorrectedCylinder_bracketL1LLN_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hPerm:RankPermutationControl ρ hρ hρ1 S hS p L hZ)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let G:=rankCorrectedLineCylinder S hS p hp R L hR (by omega) hZ F hF
    let B:=markedLineCylinderAdaptedIntegral S G
    let c:=∫η,G.1 η∂palmMeasure ρ hρ hρ1
    Tendsto (fun T:NNReal=>∫a,|(T:ℝ)⁻¹*B T a-c|∂μ) atTop (𝓝 0):=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let G:=rankCorrectedLineCylinder S hS p hp R L hR (by omega) hZ F hF
  let B:=markedLineCylinderAdaptedIntegral S G
  let c:=∫η,G.1 η∂palmMeasure ρ hρ hρ1
  let X:=fun (T:NNReal) a=>(T:ℝ)⁻¹*B T a-c
  obtain ⟨C,hC,hBound⟩:=rankCorrectedCylinder_incrementBracket ρ hρ hρ1 S hS p hp R L hR (by omega) hZ F hF
  have hB0:∀ᵐa∂μ,B 0 a=0:=(actualRankCorrectedCylinderBracket_path S hS ρ hρ hρ1 p hp R L hR (by omega) hZ F hF).mono fun a ha=>ha.1
  apply boundedProbability_L1 μ atTop X (fun T=>measurable_const.mul ((markedLineCylinderAdaptedIntegral_adapted S G T).mono (asepFiniteRangeMarkedNaturalPastLE _ T)).measurable |>.sub measurable_const) (C+|c|) (by positivity)
  · filter_upwards [eventually_ge_atTop (1:NNReal)] with T hT
    have hT0:0<(T:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0<(1:NNReal)) hT)
    filter_upwards [hBound,hB0] with a ha hb
    have H:=ha 0 T (zero_le _)
    change 0≤B T a-B 0 a∧B T a-B 0 a≤C*((T:ℝ)-(0:NNReal)) at H
    rw [hb,sub_zero,NNReal.coe_zero,sub_zero] at H
    unfold X
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hT0.le),abs_of_nonneg H.1]
    have H1:=mul_le_mul_of_nonneg_left H.2 (inv_nonneg.mpr hT0.le)
    rw [show (T:ℝ)⁻¹*(C*(T:ℝ))=C by field_simp] at H1
    linarith
  · intro ε hε
    let P:=G-lineConstCylinder c
    have hMean: (∫η,P.1 η∂palmMeasure ρ hρ hρ1)=0:=lineCylinderCenter_mean ρ hρ hρ1 G
    have H:=lineCenteredCylinder_scaledMax_general ρ hρ hρ1 S hS hsym p hp hpos L hL hZ hPerm P hMean ε hε
    apply tendsto_order.2
    constructor
    · intro x hx;exact Eventually.of_forall fun _=>hx.trans_le bot_le
    · intro x hx
      filter_upwards [(tendsto_order.1 H).2 x hx,eventually_ge_atTop (1:NNReal)] with T hT hT1
      have hT0:0<(T:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0<(1:NNReal)) hT1)
      have hInc:∀ᵐa∂μ,a∈{a|ε< |X T a|}→a∈{a|∃t:NNReal,t≤T∧ε*(T:ℝ)< |lineCylinderIntegral true S P t a|}:=by
        filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G] with a ha
        intro h
        refine ⟨T,le_rfl,?_⟩
        rw [lineCylinderCenter_integral]
        change ε< |(T:ℝ)⁻¹*B T a-c| at h
        have he:B T a=lineCylinderIntegral true S G T a:=ha T
        rw [he,show (T:ℝ)⁻¹*lineCylinderIntegral true S G T a-c=(T:ℝ)⁻¹*(lineCylinderIntegral true S G T a-(T:ℝ)*c) by field_simp] at h
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hT0.le)] at h
        have H':=mul_lt_mul_of_pos_right h hT0
        rw [show (T:ℝ)⁻¹*|lineCylinderIntegral true S G T a-(T:ℝ)*c| *(T:ℝ)=|lineCylinderIntegral true S G T a-(T:ℝ)*c| by field_simp] at H'
        exact H'
      exact (measure_mono_ae hInc).trans_lt hT
#print axioms rankCorrectedCylinder_bracketL1LLN_general
end
end ASEP1D
