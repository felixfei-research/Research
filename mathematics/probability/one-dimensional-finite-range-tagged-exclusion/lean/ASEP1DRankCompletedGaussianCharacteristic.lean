import ASEP1DRankCorrectedCharacteristicSquare
import ASEPFiniteRangeMarkedCompletedGaussianCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCompleted_gaussianCharacteristic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ,(|z|=1∨|z|=2)→z∈S) (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z)
    (F0:ℕ→LineCylinderSpace) (R0:ℕ→ℤ) (hR:∀n,0≤R0 n∧orderPhysicalSupport (R0 n) (F0 n).1)
    (u:LineJumpL2 ρ hρ hρ1 S)
    (hU:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F0 n)) atTop (𝓝 u))
    (E:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hLim:∀t,∃hG:MemLp (E t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F0 n) t) atTop (𝓝 (hG.toLp _))):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=fun t a=>actualRankMartingale S p hp t a+E t a
    let c:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+u‖^2
    Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(M ((n^2:ℕ):NNReal) a-M 0 a))∂μ) atTop (𝓝 (Real.exp (-(c/2)):ℂ)):=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hpos2:0<∑z∈embeddedSupport S,embeddedRate p z:=by rw [embeddedSupport_total];exact hpos
  let R:=actualRankMartingale S p hp
  let M:=fun t a=>R t a+E t a
  let C:=fun j=>actualRankCorrectedCylinderMartingale S ρ p hp (R0 j) (F0 j)
  let A:=rankRawArrowVector ρ hρ hρ1 S p L hZ
  let G:=fun j=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F0 j)
  let t:=fun n:ℕ=>((n^2:ℕ):NNReal)
  let F:=fun j (n:ℕ)=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(C j (t n) a-C j 0 a)) ∂μ
  let X:=fun (n:ℕ)=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(M (t n) a-M 0 a)) ∂μ
  let c:=fun j=>((Real.exp (-(‖A+G j‖^2/2))):ℂ)
  let c0:=((Real.exp (-(‖A+u‖^2/2))):ℂ)
  have hC:∀j,Tendsto (F j) atTop (𝓝 (c j)):=fun j=>rankCorrectedCylinder_gaussianCharacteristicSquare ρ hρ hρ1 S hS hsym p hp hpos (R0 j) L (hR j).1 hL hZ δ hδ hmem hlow (F0 j) (hR j).2
  have hc:Tendsto c atTop (𝓝 c0):=Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp ((((tendsto_const_nhds.add hU).norm.pow 2).div_const 2).neg))
  apply asepGenericUniformApproximationLimit F X c c0 hC hc
  intro ε he
  have hG:Tendsto (fun j=>‖G j-u‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp hU
  obtain ⟨j,hj,hj'⟩:=((tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (eventually_lt_nhds he)).and
    (hG.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))) |>.exists
  refine ⟨j,hj,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let δ:=fun a=>((n:ℝ)⁻¹*((E (t n) a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) (t n) a)-
      (E 0 a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) 0 a)))
  have hE(v:NNReal):MemLp (E v) 2 μ:=(hLim v).choose
  have hJ(v:NNReal):MemLp (asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) v) 2 μ:=asepFiniteRangeMarkedEnvMartingaleL2 _ ρ hρ hρ1 _ (embeddedRate_nonneg p hp) hpos2 _ _ v
  have hδ:MemLp δ 2 μ:=(((hE _).sub (hJ _)).sub ((hE _).sub (hJ _))).const_mul _
  have hD(v:NNReal):(∫a,(E v a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) v a)^2 ∂μ)=(v:ℝ)*‖G j-u‖^2:=by
    have H:=lineMarkedPhysicalLimitDistance ρ hρ hρ1 S hS p hp hpos L (by omega) hZ u F0 R0 hR hU v (E v) (hE v) (hLim v).choose_spec j
    simpa only [show ∀a,(E v a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) v a)^2=(asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) v a-E v a)^2 by intro a;ring] using H
  have hD2(v:NNReal):Integrable (fun a=>(E v a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) v a)^2) μ:=
    (memLp_two_iff_integrable_sq ((hE v).sub (hJ v)).aestronglyMeasurable).mp ((hE v).sub (hJ v))
  have hSq:(∫a,(δ a)^2 ∂μ)≤ε^2:=by
    calc
      _≤∫a,2*(n:ℝ)⁻¹^2*((E (t n) a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) (t n) a)^2+
        (E 0 a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) 0 a)^2) ∂μ:=by
        apply integral_mono ((memLp_two_iff_integrable_sq hδ.aestronglyMeasurable).mp hδ) (((hD2 _).add (hD2 _)).const_mul _)
        intro a;dsimp only [δ,Pi.add_apply]
        rw [mul_pow]
        nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)⁻¹)) (sq_nonneg ((E (t n) a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) (t n) a)+(E 0 a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R0 j)) (lineCylinderCoeff ρ (R0 j) (F0 j).1) 0 a)))]
      _=2*(n:ℝ)⁻¹^2*((t n:ℝ)*‖G j-u‖^2+0*‖G j-u‖^2):=by rw [integral_const_mul,integral_add (hD2 _) (hD2 _),hD,hD];norm_num
      _=2*‖G j-u‖^2:=by unfold t;push_cast;field_simp [(show (n:ℝ)≠0 by exact_mod_cast hn.ne')];ring
      _≤ε^2:=by nlinarith [norm_nonneg (G j-u)]
  have hAbs:=asepGenericProbabilityAbsoluteSquareBound μ δ hδ ε he hSq
  have hM(v:NNReal):MemLp (M v) 2 μ:=(actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos v).add (hE v)
  have hC2(v:NNReal):MemLp (C j v) 2 μ:=actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos (R0 j) (F0 j) v
  have H:=asepGenericCharacteristicIntegralDistance μ (fun a=>(n:ℝ)⁻¹*(M (t n) a-M 0 a))
    (fun a=>(n:ℝ)⁻¹*(C j (t n) a-C j 0 a))
    (((hM _).sub (hM _)).const_mul _).aestronglyMeasurable (((hC2 _).sub (hC2 _)).const_mul _).aestronglyMeasurable
    (by
      have he: (fun a=>|(n:ℝ)⁻¹*(M (t n) a-M 0 a)-(n:ℝ)⁻¹*(C j (t n) a-C j 0 a)|)=(fun a=>|δ a|):=by
        funext a;congr 1;unfold M C δ R actualRankCorrectedCylinderMartingale;ring
      rw [he];exact (hδ.integrable (by norm_num)).abs)
  have he':∀a,(n:ℝ)⁻¹*(M (t n) a-M 0 a)-(n:ℝ)⁻¹*(C j (t n) a-C j 0 a)=δ a:=by intro a;unfold M C δ R actualRankCorrectedCylinderMartingale;ring
  simp_rw [he'] at H
  exact H.trans hAbs

#print axioms rankCompleted_gaussianCharacteristic
end
end ASEP1D
