import ASEP1DActualRankScaledModuli
import ASEP1DActualRankStrongKVGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankDrift_scaledGridModulus_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hControl:RankControlAll S p δ)
    (d:ℝ) (hd:0<d):
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      (pathLaw S ρ hρ hρ1 p hp) (actualPalmScaledGridModulusEvent (lineCylinderIntegral true S (rankDriftCylinderVector S hS p hp L (by omega) hZ)) T m ε)
      ≤ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (128*d^2/(ε/4)^2):=by
  obtain ⟨G,hG⟩:=rankDrift_symmetricApprox_general ρ hρ hρ1 S hS hsym p hp hpos L (by omega) hZ δ hδ hControl d hd
  obtain ⟨R,hR,hF⟩:=G.2.2.2
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let g:=lineCylinderCoeff ρ R G.1
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hD:=embeddedSupport_nonzero S hS
  have hg:=lineCylinderCoeff_support ρ R G.1
  have hreal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0:=by intro η;rw [lineCylinderCoeff_eval ρ hρ hρ1 R G.1 hF];rfl
  obtain ⟨C,hC,HC⟩:=asepFiniteRangeSymmetricCylinderScaledGridModulus D hD (embeddedSupport_negClosed S hsym) ρ hρ hρ1 q hq hqp V g hg hreal
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let b:=rankDriftCylinderVector S hS p hp L (by omega) hZ
  let P:=lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ G
  let X:=lineCylinderIntegral true S b
  let Y:=asepFiniteRangeSymmetricCylinderAdditive D ρ q V g
  have hE:∀t:NNReal,∀a:ASEPFiniteRangeMarkedRealTimePath D,X t a-Y t a=lineCylinderIntegral true S (b+P) t a:=by
    intro t a
    change _-asepFiniteRangeSymmetricCylinderAdditive (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R G.1) t a=_
    rw [lineSymCylinderAdditive_eq ρ hρ hρ1 S hS p hp L R (by omega) hR hZ G hF,lineCylinderIntegral_add_exact,sub_neg_eq_add]
  refine ⟨C,hC,?_⟩
  intro T hT m hm ε hε
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  apply (actualPalmScaledGridModulusTransfer μ X Y T m ε).trans
  apply add_le_add (HC T hT m hm (ε/2) (by positivity))
  let Q:={a|∃t:NNReal,t≤T∧ε/4*Real.sqrt (T:ℝ)< |lineCylinderIntegral true S (b+P) t a|}
  have hIncl:actualPalmScaledPathDifferenceEvent X Y T (ε/4)=Q:=by
    ext a;unfold actualPalmScaledPathDifferenceEvent Q;simp only [mem_setOf_eq,hE]
  rw [hIncl]
  have H:=lineMarkedDual_maximal ρ hρ hρ1 S hS hsym p hp hpos L hL hZ (b+P) d hd.le hG T (ε/4*Real.sqrt (T:ℝ)) (by positivity)
  change μ Q≤_ at H
  apply H.trans_eq
  congr 1
  rw [mul_pow,Real.sq_sqrt ht.le]
  field_simp
#print axioms rankDrift_scaledGridModulus_general
end
end ASEP1D
