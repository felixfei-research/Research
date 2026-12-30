import ASEP1DMarkedEnvMaximalDistance
import ASEPFiniteRangeMarkedCylinderScaledGridModulus
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem lineMarkedEnv_scaledModulus (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (j:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace) (R:ℕ→ℤ)
    (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (M:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) M)
    (hL2:∀t,∃hG:MemLp (M t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (δ:ℝ) (hδ:0<δ):
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      (pathLaw S ρ hρ hρ1 p hp) (actualPalmScaledGridModulusEvent M T m ε)≤
      ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (δ^2/(ε/4)^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have H:∀ᶠn:ℕ in atTop,‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖<δ:=by simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp hJ δ hδ)
  obtain ⟨n,hn⟩:=H.exists
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow (R n)
  let g:=lineCylinderCoeff ρ (R n) (F n).1
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hD:=embeddedSupport_nonzero S hS
  have hg:=lineCylinderCoeff_support ρ (R n) (F n).1
  have hreal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0:=by intro η;rw [lineCylinderCoeff_eval ρ hρ hρ1 (R n) (F n).1 (hR n).2];rfl
  obtain ⟨C,hC,HC⟩:=asepFiniteRangeMarkedCylinderScaledGridModulus D hD ρ hρ hρ1 q hq hqp V g hg hreal
  let Y:=asepFiniteRangeMarkedEnvMartingale D ρ q V g
  refine ⟨C,hC,?_⟩
  intro T hT m hm ε hε
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  apply (actualPalmScaledGridModulusTransfer μ M Y T m ε).trans
  apply add_le_add (HC T hT m hm (ε/2) (by positivity))
  have hB:=lineMarkedEnvMaximalDistance ρ hρ hρ1 S hS p hp hpos L hL hZ j F R hR hJ M hM hL2 hRc n T (ε/4*Real.sqrt (T:ℝ)) (by positivity)
  have hE:actualPalmScaledPathDifferenceEvent M Y T (ε/4)={a|∃s:NNReal,s≤T∧ε/4*Real.sqrt (T:ℝ)< |Y s a-M s a|}:=by
    unfold actualPalmScaledPathDifferenceEvent
    ext a
    change (∃s:NNReal,s≤T∧ε/4*Real.sqrt (T:ℝ)< |M s a-Y s a|)↔(∃s:NNReal,s≤T∧ε/4*Real.sqrt (T:ℝ)< |Y s a-M s a|)
    constructor <;> rintro ⟨s,hs,h⟩ <;> exact ⟨s,hs,by rwa [abs_sub_comm]⟩
  rw [hE]
  apply hB.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤(T:ℝ)*δ^2/(ε/4*Real.sqrt (T:ℝ))^2:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hn.le) ht.le) (sq_nonneg _)
    _=_:=by rw [mul_pow,Real.sq_sqrt ht.le];field_simp
#print axioms lineMarkedEnv_scaledModulus
end
end ASEP1D
