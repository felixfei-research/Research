import ASEP1DRankCylinderJointCharacteristic
import ASEPFiniteRangeMarkedCompletedScaledIncrementAbs
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 7000000
theorem lineCompleted_scaledIncrementAbs (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F0:ℕ→LineCylinderSpace) (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F0 n).1)
    (u:LineJumpL2 ρ hρ hρ1 S)
    (hU:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F0 n)) atTop (𝓝 u))
    (E:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hLim:∀t,∃hG:MemLp (E t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F0 n) t) atTop (𝓝 (hG.toLp _)))
    (j n:ℕ) (hn:0<n) (s t:NNReal) (A:ℝ) (hA:0≤A) (hs:(s:ℝ)≤A) (ht:(t:ℝ)≤A) (e:ℝ) (he:0<e)
    (hsmall:4*A*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F0 j)-u‖^2≤e^2):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R j)) (lineCylinderCoeff ρ (R j) (F0 j).1)
    let N:NNReal:=(n^2:ℕ)
    let δ:=fun a=>(n:ℝ)⁻¹*((E (N*t) a-F (N*t) a)-(E (N*s) a-F (N*s) a))
    MemLp δ 2 μ∧(∫a,|δ a|∂μ)≤e:=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hpos2:0<∑z∈embeddedSupport S,embeddedRate p z:=by rw [embeddedSupport_total];exact hpos
  let F:=asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R j)) (lineCylinderCoeff ρ (R j) (F0 j).1)
  let N:NNReal:=(n^2:ℕ)
  let G:=lineJumpVector true ρ hρ hρ1 S hS p L hZ (F0 j)
  let δ:=fun a=>(n:ℝ)⁻¹*((E (N*t) a-F (N*t) a)-(E (N*s) a-F (N*s) a))
  have hE(v:NNReal):MemLp (E v) 2 μ:=(hLim v).choose
  have hJ(v:NNReal):MemLp (F v) 2 μ:=asepFiniteRangeMarkedEnvMartingaleL2 _ ρ hρ hρ1 _ (embeddedRate_nonneg p hp) hpos2 _ _ v
  have hδ:MemLp δ 2 μ:=(((hE _).sub (hJ _)).sub ((hE _).sub (hJ _))).const_mul _
  have hD(v:NNReal):(∫a,(E v a-F v a)^2 ∂μ)=(v:ℝ)*‖G-u‖^2:=by
    have H:=lineMarkedPhysicalLimitDistance ρ hρ hρ1 S hS p hp hpos L hL hZ u F0 R hR hU v (E v) (hE v) (hLim v).choose_spec j
    exact H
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

#print axioms lineCompleted_scaledIncrementAbs
end
end ASEP1D
