import ASEP1DGenericScaledLpTail
import ASEP1DMarkedEnvScaledModulus
import ASEPActualPalmTaggedProxyAllHorizonTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem lineMarkedRank_functionalComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hS4:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (j:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace) (R:ℕ→ℤ)
    (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (M:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) M)
    (hL2:∀t,∃hG:MemLp (M t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (hTerm:Tendsto (fun T:NNReal=>‖(hL2 T).choose.toLp (M T)-
      lineCylinderIntegralL2 true S ρ hρ hρ1 p hp (rankDriftCylinderVector S hS p hp L (by omega) hZ) T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
      |lineCylinderIntegral true S (rankDriftCylinderVector S hS p hp L (by omega) hZ) t a-M t a|}) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let b:=rankDriftCylinderVector S hS p hp L (by omega) hZ
  let X:=fun _ :ℕ=>lineCylinderIntegral true S b
  let Y:=fun _ :ℕ=>M
  let T:=actualPalmTaggedProxyHorizon
  have hX:actualPalmScaledModulusTight μ X T:=by
    apply actualPalmScaledModulusTightFromBound μ X T actualPalmTaggedProxyHorizonTendsto
    intro d hd
    let e:=Real.sqrt (d/128)
    have he:0<e:=by unfold e;positivity
    obtain ⟨C,hC,H⟩:=rankDrift_scaledGridModulus ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hS4 hP e he
    refine ⟨C,hC,Eventually.of_forall fun n m hm ε hε=>?_⟩
    have Hn:=H (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε
    have E:128*e^2=d:=by unfold e;rw [Real.sq_sqrt (by positivity)];ring
    rwa [E] at Hn
  have hY:actualPalmScaledModulusTight μ Y T:=by
    apply actualPalmScaledModulusTightFromBound μ Y T actualPalmTaggedProxyHorizonTendsto
    intro d hd
    let e:=Real.sqrt d
    have he:0<e:=Real.sqrt_pos.2 hd
    obtain ⟨C,hC,H⟩:=lineMarkedEnv_scaledModulus ρ hρ hρ1 S hS p hp hpos L (by omega) hZ j F R hR hJ M hM hL2 hRc e he
    refine ⟨C,hC,Eventually.of_forall fun n m hm ε hε=>?_⟩
    have Hn:=H (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε
    rwa [show e^2=d from Real.sq_sqrt hd.le] at Hn
  let Z:=fun t:NNReal=>lineCylinderIntegralL2 true S ρ hρ hρ1 p hp b t-(hL2 t).choose.toLp (M t)
  have hZ0:Z 0=0:=by
    have H:∀n,lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) 0=0:=by
      intro n
      have h:=lineDynkinL2_normSq true S hS ρ hρ hρ1 p hp hpos L (by omega) hZ (F n) 0
      simp only [NNReal.coe_zero,zero_mul] at h
      exact norm_eq_zero.mp (by nlinarith : ‖lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) 0‖=0)
    have h0: (hL2 0).choose.toLp (M 0)=0:=tendsto_nhds_unique ((hL2 0).choose_spec) (tendsto_const_nhds.congr (fun n=>(H n).symm))
    have hI:lineCylinderIntegralL2 true S ρ hρ hρ1 p hp b 0=0:=by
      have h:=lineCylinderIntegralL2_bound true S hS ρ hρ hρ1 p hp hpos b 0
      simp only [NNReal.coe_zero,zero_mul] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    unfold Z
    rw [hI,h0,sub_self]
  have hNorm:Tendsto (fun t:NNReal=>‖Z t‖/Real.sqrt (t:ℝ)) atTop (𝓝 0):=by simpa only [Z,norm_sub_rev] using hTerm
  have hFixed:∀m:ℕ,∀k:Fin m,∀ε:ℝ,0<ε→
      Tendsto (fun n=>μ {a|ε*Real.sqrt (T n:ℝ)< |X n ((k.val:NNReal)*(T n/(m:NNReal))) a-Y n ((k.val:NNReal)*(T n/(m:NNReal))) a|}) atTop (𝓝 0):=by
    intro m k ε hε
    have H:=lpScaledFixedGridTail μ Z hZ0 hNorm T actualPalmTaggedProxyHorizonTendsto actualPalmTaggedProxyHorizonPositive m k ε hε
    apply H.congr'
    apply Eventually.of_forall
    intro n
    let t:NNReal:=(k.val:NNReal)*(T n/(m:NNReal))
    apply measure_congr
    filter_upwards [Lp.coeFn_sub (lineCylinderIntegralL2 true S ρ hρ hρ1 p hp b t) ((hL2 t).choose.toLp (M t)),MemLp.coeFn_toLp (lineCylinderIntegral_memLp true S ρ hρ hρ1 p hp b t),MemLp.coeFn_toLp (hL2 t).choose] with a ha hb hc
    change Z t a=_ at ha
    change lineCylinderIntegralL2 true S ρ hρ hρ1 p hp b t a=_ at hb
    change (ε*Real.sqrt (T n:ℝ)< |Z t a|)=(ε*Real.sqrt (T n:ℝ)< |X n t a-Y n t a|)
    rw [ha,Pi.sub_apply,hb,hc]
  have H:=actualPalmScaledTightComparison μ X Y T actualPalmTaggedProxyHorizonPositive hX hY hFixed
  apply actualPalmTaggedProxyAllHorizonTransfer μ (fun t a=>lineCylinderIntegral true S b t a-M t a)
  intro ε hε
  have Hε:=H ε hε
  unfold actualPalmScaledPathDifferenceEvent X Y T at Hε
  simp_rw [actualPalmTaggedProxyHorizonSqrt] at Hε
  exact Hε
#print axioms lineMarkedRank_functionalComparison
end
end ASEP1D
