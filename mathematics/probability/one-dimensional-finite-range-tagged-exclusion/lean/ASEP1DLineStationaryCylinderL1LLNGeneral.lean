import ASEP1DLineStationaryCylinderL1LLN
import ASEP1DLineCylinderTimeLLNGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem lineStationaryL1_scaledMax_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hPerm:RankPermutationControl ρ hρ hρ1 S hS p L hZ)
    (Q:(ℤ→Bool)→ℝ) (hQM:Measurable Q) (hQI:Integrable Q (palmMeasure ρ hρ hρ1))
    (hApprox:∀d:ℝ,0<d→∃G:LineCylinderSpace,(∫η,|G.1 η-Q η|∂palmMeasure ρ hρ hρ1)<d)
    (ε:ℝ) (hε:0<ε):
    Tendsto (fun T:NNReal=>(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε*(T:ℝ)< |lineL1TimeIntegral true S Q t a-(t:ℝ)*(∫η,Q η∂palmMeasure ρ hρ hρ1)|}) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=palmMeasure ρ hρ hρ1
  let qmean:=∫η,Q η∂ν
  apply tendsto_order.2
  constructor
  · intro x hx;exact Eventually.of_forall fun T=>hx.trans_le bot_le
  · intro x hx
    obtain ⟨q,hq,hqx⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp hx
    have hqR:0<(q:ℝ):=by exact_mod_cast (show 0<q by exact_mod_cast hq)
    let d:=min (ε/4) ((q:ℝ)*ε/16)
    have hd:0<d:=by unfold d;positivity
    obtain ⟨G,hG⟩:=hApprox d hd
    let c:=∫η,G.1 η∂ν
    let P:=G-lineConstCylinder c
    have hGI:Integrable G.1 ν:=boundedMeasurable_integrable ρ hρ hρ1 _ G.2.1 G.2.2.1.choose G.2.2.1.choose_spec
    have hM:|c-qmean|≤d:=by
      unfold c qmean
      rw [←integral_sub hGI hQI]
      have HH:|(∫η,G.1 η-Q η∂ν)|≤∫η,|G.1 η-Q η|∂ν:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=ν) (f:=fun η=>G.1 η-Q η))
      exact HH.trans hG.le
    have hMean: (∫η,P.1 η∂ν)=0:=lineCylinderCenter_mean ρ hρ hρ1 G
    have hLim:=lineCenteredCylinder_scaledMax_general ρ hρ hρ1 S hS hsym p hp hpos L hL hZ hPerm P hMean (ε/2) (by positivity)
    have hsmall:∀ᶠT:NNReal in atTop, μ {a|∃t:NNReal,t≤T∧ε/2*(T:ℝ)< |lineCylinderIntegral true S P t a|}<ENNReal.ofReal ((q:ℝ)/2):=
      (tendsto_order.1 hLim).2 _ (by positivity)
    filter_upwards [hsmall,eventually_ge_atTop (1:NNReal)] with T hT hT1
    have hT0:0<(T:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0<(1:NNReal)) hT1)
    let W:=lineL1TimeIntegral true S (fun η=>|G.1 η-Q η|) T
    have hDiff:Measurable (fun η=>|G.1 η-Q η|):=by simp_rw [←Real.norm_eq_abs];exact (G.2.1.sub hQM).norm
    have hDI:Integrable (fun η=>|G.1 η-Q η|) ν:=(hGI.sub hQI).abs
    have H:=lineStationaryL1_integral_mean true S hS ρ hρ hρ1 p hp hpos (fun η=>|G.1 η-Q η|) hDiff hDI 0 T (zero_le _)
    have hWI:Integrable W μ:=H.1
    have hWN:∀a,0≤W a:=by intro a;unfold W lineL1TimeIntegral;apply intervalIntegral.integral_nonneg (by positivity);intro v hv;exact abs_nonneg _
    have hWE:(∫a,W a∂μ)≤(T:ℝ)*d:=by
      have H2:=H.2
      change (∫a,W a∂μ)=((T:ℝ)-(0:NNReal))*(∫η,|G.1 η-Q η|∂ν) at H2
      rw [NNReal.coe_zero,sub_zero] at H2
      exact H2.le.trans (mul_le_mul_of_nonneg_left hG.le hT0.le)
    let E:={a|ε*(T:ℝ)/4<W a}
    have hEM:μ E≤ENNReal.ofReal (4*d/ε):=by
      have hg:=mul_meas_ge_le_lintegral₀ (μ:=μ) (ENNReal.measurable_ofReal.comp_aemeasurable hWI.aestronglyMeasurable.aemeasurable) (ENNReal.ofReal (ε*(T:ℝ)/4))
      simp only [Function.comp_apply] at hg
      rw [←ofReal_integral_eq_lintegral_ofReal hWI (Eventually.of_forall hWN)] at hg
      have Hm:μ E≤μ {a|ENNReal.ofReal (ε*(T:ℝ)/4)≤ENNReal.ofReal (W a)}:=measure_mono fun a ha=>ENNReal.ofReal_le_ofReal ha.le
      have Htot:ENNReal.ofReal (ε*(T:ℝ)/4)*μ E≤ENNReal.ofReal ((T:ℝ)*d):=(mul_le_mul_left' Hm _).trans (hg.trans (ENNReal.ofReal_le_ofReal hWE))
      have hpos':0<ε*(T:ℝ)/4:=by positivity
      have hf:ENNReal.ofReal (ε*(T:ℝ)/4)≠0:=by simp [ENNReal.ofReal_eq_zero,not_le.mpr hpos']
      have he:ENNReal.ofReal (ε*(T:ℝ)/4)*ENNReal.ofReal (4*d/ε)=ENNReal.ofReal ((T:ℝ)*d):=by
        rw [←ENNReal.ofReal_mul hpos'.le];congr 1;field_simp
      rw [←he] at Htot
      exact (ENNReal.mul_le_mul_left hf ENNReal.ofReal_ne_top).mp Htot
    let D:={a|∃t:NNReal,t≤T∧ε/2*(T:ℝ)< |lineCylinderIntegral true S P t a|}
    have hInc:∀ᵐa∂μ,a∈{a|∃t:NNReal,t≤T∧ε*(T:ℝ)< |lineL1TimeIntegral true S Q t a-(t:ℝ)*qmean|}→a∈D∪E:=by
      filter_upwards [lineL1TimeIntegral_supDifferenceAE true S hS ρ hρ hρ1 p hp hpos G.1 Q G.2.1 hQM hGI hQI] with a ha
      intro hh
      obtain ⟨t,ht,hbad⟩:=hh
      by_contra h
      have h1:|lineCylinderIntegral true S P t a|≤ε/2*(T:ℝ):=le_of_not_gt fun hv=>h (Or.inl ⟨t,ht,hv⟩)
      have h2:W a≤ε*(T:ℝ)/4:=le_of_not_gt fun hv=>h (Or.inr hv)
      have h3:=ha T t ht
      change |lineCylinderIntegral true S G t a-lineL1TimeIntegral true S Q t a|≤W a at h3
      rw [lineCylinderCenter_integral] at h1
      have h4:|(t:ℝ)*(c-qmean)|≤(T:ℝ)*(ε/4):=by
        rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg t)]
        exact mul_le_mul (by exact_mod_cast ht) (hM.trans (min_le_left _ _)) (abs_nonneg _) hT0.le
      have hE:lineL1TimeIntegral true S Q t a-(t:ℝ)*qmean=
        -(lineCylinderIntegral true S G t a-lineL1TimeIntegral true S Q t a)+(lineCylinderIntegral true S G t a-(t:ℝ)*c)+(t:ℝ)*(c-qmean):=by ring
      rw [hE] at hbad
      have hh:|-(lineCylinderIntegral true S G t a-lineL1TimeIntegral true S Q t a)+(lineCylinderIntegral true S G t a-(t:ℝ)*c)+(t:ℝ)*(c-qmean)|≤ε*(T:ℝ):=by
        apply (abs_add_le _ _).trans
        apply (add_le_add_right (abs_add_le _ _) _).trans
        rw [abs_neg]
        linarith
      exact (not_lt_of_ge hh) hbad
    have hEbound:μ E≤ENNReal.ofReal ((q:ℝ)/4):=hEM.trans (ENNReal.ofReal_le_ofReal (by
      have hd1:=min_le_right (ε/4) ((q:ℝ)*ε/16)
      unfold d
      apply (div_le_iff₀ hε).2
      linarith))
    change μ _<x
    apply ((measure_mono_ae hInc).trans (measure_union_le D E)).trans_lt
    apply (add_le_add hT.le hEbound).trans_lt
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply (ENNReal.ofReal_le_ofReal (by linarith: (q:ℝ)/2+(q:ℝ)/4≤(q:ℝ))).trans_lt
    simpa using hqx
#print axioms lineStationaryL1_scaledMax_general
end
end ASEP1D
