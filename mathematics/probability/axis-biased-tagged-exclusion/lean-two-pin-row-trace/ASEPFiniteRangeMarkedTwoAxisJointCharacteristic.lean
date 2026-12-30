import ASEPFiniteRangeMarkedCylinderMartingaleScale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedTwoAxisJointCharacteristic (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (hRg:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hRh:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (W n) (h n) η).im=0)
    (u v:ASEPFiniteRangeArrowL2 D)
    (hu:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hv:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (W n) (h n) (hh n))) atTop (𝓝 v))
    (E H:NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)
    (hE:∀t,∃hG:MemLp (E t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (hH:∀t,∃hG:MemLp (H t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (W n) (h n) t) atTop (𝓝 (hG.toLp _)))
    {I:Type*} [Fintype I] (a b:I→ℝ) (m:ℕ) (sel:ℕ→I) (w:ℕ→NNReal) (hw:∀i,w i≤1):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let X:=fun t z=>asepFiniteRangeMarkedAxisRawMartingale D p 0 t z+E t z
    let Y:=fun t z=>asepFiniteRangeMarkedAxisRawMartingale D p 1 t z+H t z
    let T:=fun i=>∑j∈Finset.range i,w j
    let U:=asepFiniteRangeRawTagArrowField ρ D p 0+u
    let Z:=asepFiniteRangeRawTagArrowField ρ D p 1+v
    let c:=fun i=>‖(a i:ℂ)•U+(b i:ℂ)•Z‖^2
    Tendsto (fun n:ℕ=>∫z,asepCharacteristicPhase ((n:ℝ)⁻¹*(∑i∈Finset.range m,
      (a (sel i)*(X (((n^2:ℕ):NNReal)*T (i+1)) z-X (((n^2:ℕ):NNReal)*T i) z)+
       b (sel i)*(Y (((n^2:ℕ):NNReal)*T (i+1)) z-Y (((n^2:ℕ):NNReal)*T i) z)))) ∂μ) atTop
      (𝓝 (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*c (sel i))/2):ℂ)):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let V':=fun (i:I) n=>V n∪W n
  let g':=fun (i:I) n B=>(a i:ℂ)*g n B-((-b i:ℝ):ℂ)*h n B
  have hg':∀i n B,¬B⊆V' i n→g' i n B=0:=fun i n=>actualPalmCylinderUnionSubSupport (V n) (W n) _ _ (asepScaledCylinderSupport _ _ (hg n) (a i)) (asepScaledCylinderSupport _ _ (hh n) (-b i))
  have hRg':∀i n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V' i n) (g' i n) η).im=0:=by
    intro i n η
    have he:=congrFun (actualPalmCylinderUnionSubEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (W n)
      (fun B=>(a i:ℂ)*g n B) (fun B=>((-b i:ℝ):ℂ)*h n B) (asepScaledCylinderSupport _ _ (hg n) _) (asepScaledCylinderSupport _ _ (hh n) _)) η
    change actualCylinderEval ρ _ (V' i n) (g' i n) η=_ at he
    rw [he,Pi.sub_apply,actualCylinderEvalScale,actualCylinderEvalScale,Complex.sub_im,Complex.mul_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_im,hRg,hRh]
    ring
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  have hGraph(i:I)(n:ℕ):asepFiniteRangeMarkedCylinderGraphVector D ρ p (V' i n) (g' i n) (hg' i n)=
      (a i:ℂ)•asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)-((-b i:ℝ):ℂ)•asepFiniteRangeMarkedCylinderGraphVector D ρ p (W n) (h n) (hh n):=by
    let g0:=fun B:Finset Site=>(a i:ℂ)*g n B
    let h0:=fun B:Finset Site=>((-b i:ℝ):ℂ)*h n B
    have hg0:=asepScaledCylinderSupport (V n) (g n) (hg n) (a i)
    have hh0:=asepScaledCylinderSupport (W n) (h n) (hh n) (-b i)
    have he:asepFiniteRangeMarkedCylinderGraphVector D ρ p (V' i n) (g' i n) (hg' i n)=
      asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) g0 hg0-asepFiniteRangeMarkedCylinderGraphVector D ρ p (W n) h0 hh0:=by
      apply Subtype.ext
      change (actualPalmCylinderLp _ _ _,asepFiniteRangeCylinderGeneratorLp ρ D p _ _ _) = _
      rw [actualPalmCylinderUnionSubLp (V n) (W n) g0 h0 hg0 hh0,asepFiniteRangeCylinderUnionSubGeneratorLp D ρ hρ hρ1 p (V n) (W n) g0 h0 hg0 hh0]
      rfl
    rw [he,asepFiniteRangeMarkedCylinderScaleGraph D ρ hρ hρ1 p (V n) (g n) (hg n) (a i),asepFiniteRangeMarkedCylinderScaleGraph D ρ hρ hρ1 p (W n) (h n) (hh n) (-b i)]
  let u':=fun i=>(a i:ℂ)•u-((-b i:ℝ):ℂ)•v
  have hU':∀i,Tendsto (fun n=>G (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V' i n) (g' i n) (hg' i n))) atTop (𝓝 (u' i)):=by
    intro i
    simp_rw [hGraph,map_sub,map_smul]
    exact ((hu.const_smul (a i:ℂ)).sub (hv.const_smul ((-b i:ℝ):ℂ)))
  let E':=fun i t z=>a i*E t z-(-b i)*H t z
  have hL':∀i t,∃hG:MemLp (E' i t) 2 μ,Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V' i n) (g' i n) t) atTop (𝓝 (hG.toLp _)):=by
    intro i t
    let hEi:MemLp (E t) 2 μ:=(hE t).choose
    let hHi:MemLp (H t) 2 μ:=(hH t).choose
    refine ⟨(hEi.const_mul _).sub (hHi.const_mul _),?_⟩
    have he:∀n,asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V' i n) (g' i n) t=
      a i • asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t-
      (-b i) • asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (W n) (h n) t:=by
        intro n
        let g0:=fun B:Finset Site=>(a i:ℂ)*g n B
        let h0:=fun B:Finset Site=>((-b i:ℝ):ℂ)*h n B
        have hg0:=asepScaledCylinderSupport (V n) (g n) (hg n) (a i)
        have hh0:=asepScaledCylinderSupport (W n) (h n) (hh n) (-b i)
        change asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n∪W n) (fun B=>g0 B-h0 B) t=_
        rw [asepFiniteRangeMarkedCylinderMartingaleL2UnionSub D ρ hρ hρ1 p hp hpos (V n) (W n) g0 h0 hg0 hh0 t,
          asepFiniteRangeMarkedCylinderMartingaleL2Scale D ρ hρ hρ1 p hp hpos (V n) (g n) (hg n) t (a i),
          asepFiniteRangeMarkedCylinderMartingaleL2Scale D ρ hρ hρ1 p hp hpos (W n) (h n) (hh n) t (-b i)]
    simp_rw [he]
    have hEE:=((hE t).choose_spec.const_smul (a i)).sub ((hH t).choose_spec.const_smul (-b i))
    rw [←MemLp.toLp_const_smul,←MemLp.toLp_const_smul,←MemLp.toLp_sub] at hEE
    simpa only [E',Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using hEE
  let k':=fun i=>(fun z=>a i*asepFiniteRangeMarkedAxisJumpWeight D 0 z)+(fun z=>b i*asepFiniteRangeMarkedAxisJumpWeight D 1 z)
  have hraw(i:I)(t:NNReal)(z:_):asepFiniteRangeMarkedWeightedRawMartingale D p (k' i) t z=
      a i*asepFiniteRangeMarkedAxisRawMartingale D p 0 t z+b i*asepFiniteRangeMarkedAxisRawMartingale D p 1 t z:=by
    unfold k'
    rw [asepFiniteRangeMarkedWeightedRawAdd,asepFiniteRangeMarkedWeightedRawSMul,asepFiniteRangeMarkedWeightedRawSMul,asepFiniteRangeMarkedWeightedRawAxis,asepFiniteRangeMarkedWeightedRawAxis]
  have hfield(i:I):asepFiniteRangeWeightedRawTagArrowField ρ D p (k' i)+u' i=
      (a i:ℂ)•(asepFiniteRangeRawTagArrowField ρ D p 0+u)+(b i:ℂ)•(asepFiniteRangeRawTagArrowField ρ D p 1+v):=by
    unfold k' u'
    rw [asepFiniteRangeWeightedRawTagArrowAdd,asepFiniteRangeWeightedRawTagArrowSMul,asepFiniteRangeWeightedRawTagArrowSMul,
      asepFiniteRangeWeightedRawTagArrowAxis,asepFiniteRangeWeightedRawTagArrowAxis,Complex.ofReal_neg,neg_smul]
    simp_rw [smul_add]
    abel
  have HH:=asepFiniteRangeMarkedCompletedJointCharacteristic D hD ρ hρ hρ1 p hp hpos k' V' g' hg' hRg' u' hU' E' hL' m sel w hw
  dsimp only at HH
  simp_rw [hfield,hraw,E'] at HH
  have hEq:∀i s t z,
    (a i*asepFiniteRangeMarkedAxisRawMartingale D p 0 t z+b i*asepFiniteRangeMarkedAxisRawMartingale D p 1 t z+(a i*E t z- -b i*H t z))-
    (a i*asepFiniteRangeMarkedAxisRawMartingale D p 0 s z+b i*asepFiniteRangeMarkedAxisRawMartingale D p 1 s z+(a i*E s z- -b i*H s z))=
    a i*((asepFiniteRangeMarkedAxisRawMartingale D p 0 t z+E t z)-(asepFiniteRangeMarkedAxisRawMartingale D p 0 s z+E s z))+
    b i*((asepFiniteRangeMarkedAxisRawMartingale D p 1 t z+H t z)-(asepFiniteRangeMarkedAxisRawMartingale D p 1 s z+H s z)):=by intro i s t z;ring
  simpa only [hEq] using HH

#print axioms asepFiniteRangeMarkedTwoAxisJointCharacteristic
end
end ASEPTwoPin
