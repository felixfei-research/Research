import ASEP1DActualRankMartingaleMaximal
import ASEP1DLineDualMaximal
import ASEPFiniteRangeSymmetricCylinderScaledGridModulus
import ASEPActualPalmScaledGridModulusTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem rankMartingale_scaledGridModulus (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z):
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      (pathLaw S ρ hρ hρ1 p hp) (actualPalmScaledGridModulusEvent (actualRankMartingale S p hp) T m ε)
      ≤ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/ε^4):=by
  let J:=rankSquareCoefficientBound S p
  let K:=rankFourthStepConstant S p
  have hB:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hR:=rankStepRateBound_nonneg S p hp
  have hE:=rankTaylorErrorConstant_nonneg S p
  have hK:0≤K:=by unfold K rankFourthStepConstant fourthLinearConstant;positivity
  let C:=4*J^2+3*K
  have hC:0≤C:=by unfold C;positivity
  have H(r d:NNReal)(ε:ℝ)(hε:0<ε):
      (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤d∧ε < |actualRankMartingale S p hp (r+t) a-actualRankMartingale S p hp r a|}
      ≤ENNReal.ofReal (C*((d:ℝ)^2+(d:ℝ))/ε^4):=by
    apply (actualRankMartingale_intervalFourthMaximal S hS ρ hρ hρ1 p hp hpos r d ε hε).trans
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    change 4*J^2*(d:ℝ)^2+3*K*(d:ℝ)≤C*((d:ℝ)^2+(d:ℝ))
    unfold C
    have h1:0≤4*J^2*(d:ℝ):=mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J)) d.2
    have h2:0≤3*K*(d:ℝ)^2:=mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg _)
    linarith only [h1,h2]
  refine ⟨C,hC,?_⟩
  intro T hT m hm ε hε
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let I:=actualRankMartingale S p hp
  let D:=T/(m:NNReal)
  let E:=fun j:Fin m=>{a|∃t:NNReal,t≤D∧ε*Real.sqrt (T:ℝ)< |I ((j.val:NNReal)*D+t) a-I ((j.val:NNReal)*D) a|}
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  have he:0<ε*Real.sqrt (T:ℝ):=mul_pos hε (Real.sqrt_pos.2 ht)
  let R:=C*((D:ℝ)^2+(D:ℝ))/(ε*Real.sqrt (T:ℝ))^4
  change μ {a|∃j:Fin m,a∈E j}≤_
  rw [show {a|∃j:Fin m,a∈E j}=⋃j:Fin m,E j by ext a;simp]
  apply (measure_iUnion_fintype_le μ E).trans
  calc
    (∑j:Fin m,μ (E j))≤∑j:Fin m,ENNReal.ofReal R:=Finset.sum_le_sum (fun j _=>H _ D _ he)
    _=ENNReal.ofReal ((m:ℝ)*R):=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    _=ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/ε^4):=by
      congr 1
      unfold R D
      push_cast
      rw [mul_pow,show (Real.sqrt (T:ℝ))^4=(T:ℝ)^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt ht.le]]
      field_simp
theorem rankDrift_scaledGridModulus (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hS4:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (d:ℝ) (hd:0<d):
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      (pathLaw S ρ hρ hρ1 p hp) (actualPalmScaledGridModulusEvent (lineCylinderIntegral true S (rankDriftCylinderVector S hS p hp L (by omega) hZ)) T m ε)
      ≤ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (128*d^2/(ε/4)^2):=by
  obtain ⟨G,hG⟩:=rankDrift_symmetricApprox ρ hρ hρ1 S hS hsym p hp hpos L (by omega) hZ δ hδ hS4 hP d hd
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
#print axioms rankMartingale_scaledGridModulus
#print axioms rankDrift_scaledGridModulus
end
end ASEP1D
