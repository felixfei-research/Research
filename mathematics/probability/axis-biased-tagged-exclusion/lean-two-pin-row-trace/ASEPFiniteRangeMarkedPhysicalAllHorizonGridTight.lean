import ASEPGenericAllHorizonGridTightFromBound
import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalJointWeak
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 9000000
theorem asepFiniteRangeMarkedPhysicalAllHorizonGridTight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean D p.rate k|/2<R0) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
      let d:=asepFiniteRangeMatchedDifference D hU p.rate R0 hR0
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg R0 hR0)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2):
    asepAllHorizonGridTight (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg) (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
  let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k
  obtain ⟨V,g,hg,r,rB,u,hRg,hGradU,hML,hM,hBAd,hr,hrB,hXL,hX,hXB,hBp,hBS,hXLin,hXCad,hXE2,hXP⟩:=
    asepFiniteRangeActualMarkedTaggedKVFunctionalMomentData ρ hρ hρ1 D hD hU hSym p R0 hR0 K C hK hC hform hsector hv k
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
  let R:=asepFiniteRangeMarkedAxisRawMartingale D p.rate k
  let X:=fun t z=>R t z+M t z
  have hRc:∀ᵐz∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal z) (𝓝[≥] t) (𝓝 (M t.toNNReal z)):=by
    filter_upwards [hXCad,asepFiniteRangeMarkedRawMartingaleRightContinuousAE D ρ hρ hρ1 p.rate p.nonneg p.positive k] with z hx hy
    intro t ht
    have hh:∀s:NNReal,M s z=X s z-R s z:=by intro s;unfold X;ring
    simp_rw [hh]
    exact (hx.2.1 t ht).sub (hy t ht)
  apply asepAllHorizonGridTightFromBound μ F
  intro ε hε δ hδ
  let e:=ε/8
  let d:=Real.sqrt (δ/2)*e
  have hd:0<d:=by unfold d e;positivity
  let G:=fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p.rate p.nonneg p.positive (asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))
  obtain ⟨n,hn⟩:=((Metric.tendsto_nhds.mp hGradU d hd).mono fun n h=>by simpa [dist_eq_norm,G] using h).exists
  let Y:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p.rate (asepFiniteRangeMarkedAxisJumpWeight D k) (V n) (g n)
  obtain ⟨C0,hC0,H0⟩:=asepFiniteRangeMarkedAxisCorrectedScaledGridModulus (k:=k) D hD ρ hρ hρ1 p.rate p.nonneg p.positive (V n) (g n) (hg n) (hRg n)
  refine ⟨C0/(ε/4)^4,by positivity,?_⟩
  intro m hm
  have hP:∀ᶠT:NNReal in atTop,μ (actualPalmScaledPathDifferenceEvent F X T (ε/4))≤ENNReal.ofReal (δ/2):=
    (hXP (ε/4) (by positivity)).eventually (eventually_le_nhds (by positivity))
  filter_upwards [hP,eventually_gt_atTop (0:NNReal)] with T hPT hT
  have hT0:0<(T:ℝ):=by exact_mod_cast hT
  have hQ:=asepFiniteRangeMarkedCompletedEnvMaximalDistance D hD ρ hρ hρ1 p.rate p.nonneg p.positive V g hg hRg u hGradU M hM hML hRc n T (e*Real.sqrt (T:ℝ)) (by positivity)
  have heq:actualPalmScaledPathDifferenceEvent X Y T e={z|∃s:NNReal,s≤T∧e*Real.sqrt (T:ℝ)< |asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) s z-M s z|}:=by
    ext z
    unfold actualPalmScaledPathDifferenceEvent X Y asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale
    simp_rw [asepFiniteRangeMarkedWeightedRawAxis]
    have hh:∀s:NNReal,R s z+M s z-(asepFiniteRangeMarkedAxisRawMartingale D p.rate k s z+asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) s z)=M s z-asepFiniteRangeMarkedEnvMartingale D ρ p.rate (V n) (g n) s z:=by intro s;unfold R;ring
    simp only [Set.mem_setOf_eq]
    apply exists_congr
    intro s
    rw [hh,abs_sub_comm]
  have hQ':μ (actualPalmScaledPathDifferenceEvent X Y T e)≤ENNReal.ofReal (δ/2):=by
    rw [heq]
    apply hQ.trans
    apply ENNReal.ofReal_le_ofReal
    change (T:ℝ)*‖G n-u‖^2/(e*Real.sqrt (T:ℝ))^2≤δ/2
    have H:‖G n-u‖^2≤d^2:=(sq_le_sq₀ (norm_nonneg _) hd.le).mpr hn.le
    calc
      _≤(T:ℝ)*d^2/(e*Real.sqrt (T:ℝ))^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hT0.le) (sq_nonneg _)
      _=δ/2:=by unfold d;rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hT0.le];field_simp [show e≠0 by unfold e;positivity]
  apply (actualPalmScaledGridModulusTransfer μ F X T m ε).trans
  have HT:=actualPalmScaledGridModulusTransfer μ X Y T m (ε/2)
  have H0':μ (actualPalmScaledGridModulusEvent Y T m (ε/4))≤ENNReal.ofReal (C0*(1/(m:ℝ)+4/(T:ℝ)+4*(m:ℝ)/(T:ℝ)^2)/(ε/4)^4):=H0 T hT m hm (ε/4) (by positivity)
  have HT':μ (actualPalmScaledGridModulusEvent X T m (ε/2))≤ENNReal.ofReal (C0*(1/(m:ℝ)+4/(T:ℝ)+4*(m:ℝ)/(T:ℝ)^2)/(ε/4)^4)+ENNReal.ofReal (δ/2):=by
    apply HT.trans
    rw [show ε/2/2=ε/4 by ring,show ε/2/4=e by unfold e;ring]
    exact add_le_add H0' hQ'
  apply (add_le_add HT' hPT).trans
  rw [add_assoc,←ENNReal.ofReal_add (by positivity) (by positivity)]
  have he:δ/2+δ/2=δ:=by ring
  rw [he]
  apply le_of_eq
  congr 2 <;> ring
#print axioms asepFiniteRangeMarkedPhysicalAllHorizonGridTight
end
end ASEPTwoPin
