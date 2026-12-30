import ASEPGenericDoubleLimitTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedCompletedGaussianCharacteristic (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ASEPFiniteRangeArrowL2 D)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (E:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)
    (hL:∀t,∃hG:MemLp (E t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _))):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=fun t a=>asepFiniteRangeMarkedWeightedRawMartingale D p k t a+E t a
    let c:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+u‖^2
    Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(M ((n^2:ℕ):NNReal) a-M 0 a)) ∂μ) atTop (𝓝 (Real.exp (-(c/2)):ℂ)):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let R:=asepFiniteRangeMarkedWeightedRawMartingale D p k
  let M:=fun t a=>R t a+E t a
  let C:=fun j=>asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k (V j) (g j)
  let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
  let G:=fun j=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V j) (g j) (hg j))
  let t:=fun n:ℕ=>((n^2:ℕ):NNReal)
  let F:=fun j (n:ℕ)=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(C j (t n) a-C j 0 a)) ∂μ
  let X:=fun (n:ℕ)=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(M (t n) a-M 0 a)) ∂μ
  let c:=fun j=>((Real.exp (-(‖A+G j‖^2/2))):ℂ)
  let c0:=((Real.exp (-(‖A+u‖^2/2))):ℂ)
  have hC:∀j,Tendsto (F j) atTop (𝓝 (c j)):=fun j=>asepFiniteRangeMarkedCorrectedGaussianCharacteristicSquare D hD ρ hρ hρ1 p hp hpos k (V j) (g j) (hg j) (hR j)
  have hc:Tendsto c atTop (𝓝 c0):=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp ((((tendsto_const_nhds.add hU).norm.pow 2).div_const 2).neg))
  apply asepGenericUniformApproximationLimit F X c c0 hC hc
  intro ε he
  have hG:Tendsto (fun j=>‖G j-u‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp hU
  obtain ⟨j,hj,hj'⟩:=((tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (eventually_lt_nhds he)).and
    (hG.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))) |>.exists
  refine ⟨j,hj,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let δ:=fun a=>((n:ℝ)⁻¹*((E (t n) a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) (t n) a)-
      (E 0 a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) 0 a)))
  have hE(v:NNReal):MemLp (E v) 2 μ:=(hL v).choose
  have hJ(v:NNReal):MemLp (asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) v) 2 μ:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos (V j) (g j) v
  have hδ:MemLp δ 2 μ:=(((hE _).sub (hJ _)).sub ((hE _).sub (hJ _))).const_mul _
  have hD(v:NNReal):(∫a,(E v a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) v a)^2 ∂μ)=(v:ℝ)*‖G j-u‖^2:=by
    have H:=asepFiniteRangeMarkedPhysicalMartingaleLimitDistance D hD ρ hρ hρ1 p hp hpos V g hg hR u hU v (E v) (hE v) (hL v).choose_spec j
    simpa only [show ∀a,(E v a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) v a)^2=(asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) v a-E v a)^2 by intro a;ring] using H
  have hD2(v:NNReal):Integrable (fun a=>(E v a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) v a)^2) μ:=
    (memLp_two_iff_integrable_sq ((hE v).sub (hJ v)).aestronglyMeasurable).mp ((hE v).sub (hJ v))
  have hSq:(∫a,(δ a)^2 ∂μ)≤ε^2:=by
    calc
      _≤∫a,2*(n:ℝ)⁻¹^2*((E (t n) a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) (t n) a)^2+
        (E 0 a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) 0 a)^2) ∂μ:=by
        apply integral_mono ((memLp_two_iff_integrable_sq hδ.aestronglyMeasurable).mp hδ) (((hD2 _).add (hD2 _)).const_mul _)
        intro a;dsimp only [δ,Pi.add_apply]
        rw [mul_pow]
        nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)⁻¹)) (sq_nonneg ((E (t n) a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) (t n) a)+(E 0 a-asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j) 0 a)))]
      _=2*(n:ℝ)⁻¹^2*((t n:ℝ)*‖G j-u‖^2+0*‖G j-u‖^2):=by rw [integral_const_mul,integral_add (hD2 _) (hD2 _),hD,hD];norm_num
      _=2*‖G j-u‖^2:=by unfold t;push_cast;field_simp [(show (n:ℝ)≠0 by exact_mod_cast hn.ne')];ring
      _≤ε^2:=by nlinarith [norm_nonneg (G j-u)]
  have hAbs:=asepGenericProbabilityAbsoluteSquareBound μ δ hδ ε he hSq
  have hM(v:NNReal):MemLp (M v) 2 μ:=(asepFiniteRangeMarkedWeightedRawMartingaleL2 D ρ hρ hρ1 p hp hpos k v).add (hE v)
  have hC2(v:NNReal):MemLp (C j v) 2 μ:=asepFiniteRangeMarkedWeightedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos k (V j) (g j) v
  have H:=asepGenericCharacteristicIntegralDistance μ (fun a=>(n:ℝ)⁻¹*(M (t n) a-M 0 a))
    (fun a=>(n:ℝ)⁻¹*(C j (t n) a-C j 0 a))
    (((hM _).sub (hM _)).const_mul _).aestronglyMeasurable (((hC2 _).sub (hC2 _)).const_mul _).aestronglyMeasurable
    (by
      have he: (fun a=>|(n:ℝ)⁻¹*(M (t n) a-M 0 a)-(n:ℝ)⁻¹*(C j (t n) a-C j 0 a)|)=(fun a=>|δ a|):=by
        funext a;congr 1;unfold M C δ R asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale;ring
      rw [he];exact (hδ.integrable (by norm_num)).abs)
  have he':∀a,(n:ℝ)⁻¹*(M (t n) a-M 0 a)-(n:ℝ)⁻¹*(C j (t n) a-C j 0 a)=δ a:=by intro a;unfold M C δ R asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale;ring
  simp_rw [he'] at H
  exact H.trans hAbs

#print axioms asepFiniteRangeMarkedCompletedGaussianCharacteristic
end
end ASEPTwoPin
