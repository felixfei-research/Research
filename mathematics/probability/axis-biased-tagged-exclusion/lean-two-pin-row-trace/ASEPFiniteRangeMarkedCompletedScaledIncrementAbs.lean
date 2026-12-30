import ASEPFiniteRangeMarkedCylinderJointCharacteristic
import ASEPGenericProbabilityAbsoluteSquareBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCompletedScaledIncrementAbs (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ASEPFiniteRangeArrowL2 D)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (E:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)
    (hL:∀t,∃hG:MemLp (E t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (j n:ℕ) (hn:0<n) (s t:NNReal) (A:ℝ) (hA:0≤A) (hs:(s:ℝ)≤A) (ht:(t:ℝ)≤A) (e:ℝ) (he:0<e)
    (hsmall:4*A*‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V j) (g j) (hg j))-u‖^2≤e^2):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j)
    let N:NNReal:=(n^2:ℕ)
    let δ:=fun a=>(n:ℝ)⁻¹*((E (N*t) a-F (N*t) a)-(E (N*s) a-F (N*s) a))
    MemLp δ 2 μ∧(∫a,|δ a| ∂μ)≤e:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvMartingale D ρ p (V j) (g j)
  let N:NNReal:=(n^2:ℕ)
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V j) (g j) (hg j))
  let δ:=fun a=>(n:ℝ)⁻¹*((E (N*t) a-F (N*t) a)-(E (N*s) a-F (N*s) a))
  have hE(v:NNReal):MemLp (E v) 2 μ:=(hL v).choose
  have hJ(v:NNReal):MemLp (F v) 2 μ:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos (V j) (g j) v
  have hδ:MemLp δ 2 μ:=(((hE _).sub (hJ _)).sub ((hE _).sub (hJ _))).const_mul _
  have hD(v:NNReal):(∫a,(E v a-F v a)^2 ∂μ)=(v:ℝ)*‖G-u‖^2:=by
    have H:=asepFiniteRangeMarkedPhysicalMartingaleLimitDistance D hD ρ hρ hρ1 p hp hpos V g hg hR u hU v (E v) (hE v) (hL v).choose_spec j
    simpa only [show ∀a,(E v a-F v a)^2=(F v a-E v a)^2 by intro a;ring] using H
  have hD2(v:NNReal):Integrable (fun a=>(E v a-F v a)^2) μ:=
    (memLp_two_iff_integrable_sq ((hE v).sub (hJ v)).aestronglyMeasurable).mp ((hE v).sub (hJ v))
  have hSq:(∫a,(δ a)^2 ∂μ)≤e^2:=by
    calc
      _≤∫a,2*(n:ℝ)⁻¹^2*((E (N*t) a-F (N*t) a)^2+(E (N*s) a-F (N*s) a)^2) ∂μ:=by
        apply integral_mono ((memLp_two_iff_integrable_sq hδ.aestronglyMeasurable).mp hδ) (((hD2 _).add (hD2 _)).const_mul _)
        intro a;dsimp only [δ,Pi.add_apply];rw [mul_pow]
        nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)⁻¹)) (sq_nonneg ((E (N*t) a-F (N*t) a)+(E (N*s) a-F (N*s) a)))]
      _=2*(n:ℝ)⁻¹^2*((((N*t:NNReal):ℝ))*‖G-u‖^2+(((N*s:NNReal):ℝ))*‖G-u‖^2):=by rw [integral_const_mul,integral_add (hD2 _) (hD2 _),hD,hD]
      _=2*((t:ℝ)+(s:ℝ))*‖G-u‖^2:=by unfold N;push_cast;field_simp [(show (n:ℝ)≠0 by exact_mod_cast hn.ne')]
      _≤4*A*‖G-u‖^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg ‖G-u‖),mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ‖G-u‖)]
      _≤e^2:=hsmall
  exact ⟨hδ,asepGenericProbabilityAbsoluteSquareBound μ δ hδ e he hSq⟩

#print axioms asepFiniteRangeMarkedCompletedScaledIncrementAbs
end
end ASEPTwoPin
