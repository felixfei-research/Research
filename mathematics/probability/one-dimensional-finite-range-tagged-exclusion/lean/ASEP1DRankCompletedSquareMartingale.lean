import ASEP1DRankCompletedBracketL1
import ASEP1DActualRankFunctionalKV
import ASEPActualPalmMarkedCompletedCorrectedBracketMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem rankCompletedSquareMartingale (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (j:LineJumpL2 ρ hρ hρ1 S) (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (M:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hM:∀t,∃hG:MemLp (M t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t) atTop (𝓝 (hG.toLp _)))
    (hN:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) (fun t a=>actualRankMartingale S p hp t a+M t a)):
    ∃Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1),∃B:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,
      let μ:=pathLaw S ρ hρ hρ1 p hp
      let N:=fun t a=>actualRankMartingale S p hp t a+M t a
      Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2) atTop (𝓝 Q)∧
      (∫η,Q η∂palmMeasure ρ hρ hρ1)=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2∧
      (∀ᵐη∂palmMeasure ρ hρ hρ1,0≤Q η)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ (fun t a=>(N t a)^2-B t a)∧
      (∀ᵐa∂μ,(∀t,B t a=lineL1TimeIntegral true S Q t a)∧B 0 a=0∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a))∧
      (∀t,Integrable (B t) μ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let N:=fun t a=>actualRankMartingale S p hp t a+M t a
  let G:=fun n=>rankCorrectedLineCylinder S hS p hp (R n) L (hR n).1 hL hZ (F n) (hR n).2
  obtain ⟨Q,hQ⟩:=rankCorrectedCoefficientL1_limit S hS ρ hρ hρ1 p hp hpos L hL hZ F R hR j hJ
  obtain ⟨B,hBJ,hBA,hBP⟩:=rankCompletedBracket_path S hS ρ hρ hρ1 p hp hpos L hL hZ F R hR Q hQ
  have hBE:=hBP.mono fun a ha=>ha.1
  have hBI:∀t,∃hBT:MemLp (B t) 1 μ,∃hCT:∀n,MemLp (markedLineCylinderAdaptedIntegral S (G n) t) 1 μ,
      Tendsto (fun n=>(hCT n).toLp (markedLineCylinderAdaptedIntegral S (G n) t)) atTop (𝓝 (hBT.toLp (B t))):=by
    intro t
    obtain ⟨hBT,hCT,H,_⟩:=rankCompletedBracket_L1 S hS ρ hρ hρ1 p hp hpos L hL hZ F R hR Q hQ B hBE t
    exact ⟨hBT,hCT,H⟩
  have hNL:∀t,MemLp (N t) 2 μ:=fun t=>(actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t).add (hM t).choose
  refine ⟨Q,B,hQ,rankCorrectedCoefficientL1_limitMean S hS ρ hρ hρ1 p hp L hL hZ F R hR j hJ Q hQ,
    rankCorrectedCoefficientL1_limitNonnegative S hS ρ hρ hρ1 p hp L hL hZ F R hR Q hQ,?_,hBP,fun t=>memLp_one_iff_integrable.mp (hBI t).choose⟩
  refine ⟨fun t=>((hN.1 t).pow 2).sub (hBA t),fun t=>((memLp_two_iff_integrable_sq (hNL t).aestronglyMeasurable).mp (hNL t)).sub (memLp_one_iff_integrable.mp (hBI t).choose),?_⟩
  intro s t hst U hU
  have hU':MeasurableSet U:=asepFiniteRangeMarkedNaturalPastLE _ s U hU
  let P:=fun n v=>actualRankCorrectedCylinderMartingale S ρ p hp (R n) (F n) v
  let C:=fun n v=>markedLineCylinderAdaptedIntegral S (G n) v
  have hPL:=fun n v=>actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos (R n) (F n) v
  have hPT(v:NNReal):Tendsto (fun n=>(hPL n v).toLp (P n v)) atTop (𝓝 ((hNL v).toLp (N v))):=by
    let raw:=(actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos v).toLp _
    have H: Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) v) atTop (𝓝 ((hM v).choose.toLp (M v))):=(hM v).choose_spec
    have H2:=(tendsto_const_nhds (f:=atTop) (x:=raw)).add H
    have hE:raw+(hM v).choose.toLp (M v)=(hNL v).toLp (N v):=by
      unfold raw N
      rw [←MemLp.toLp_add];rfl
    rw [hE] at H2
    apply H2.congr
    intro n
    have H3:=lineMarkedLiftedDynkin_L2 ρ hρ hρ1 S hS p hp hpos L (R n) hL (hR n).1 hZ (F n) (hR n).2 v
    change raw+lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) v=(hPL n v).toLp (P n v)
    rw [H3]
    unfold P actualRankCorrectedCylinderMartingale asepFiniteRangeMarkedCylinderMartingaleL2Vector raw
    rw [←MemLp.toLp_add];rfl
  have hSquare(v:NNReal):Tendsto (fun n=>∫a in U,(P n v a)^2∂μ) atTop (𝓝 (∫a in U,(N v a)^2∂μ)):=
    actualPalmL2SetSquareLimit μ U hU' _ (fun n=>hPL n v) (N v) (hNL v) (hPT v)
  have hBracket(v:NNReal):Tendsto (fun n=>∫a in U,C n v a∂μ) atTop (𝓝 (∫a in U,B v a∂μ)):=
    actualPalmL1SetIntegralLimit μ U _ (hBI v).choose_spec.choose (B v) (hBI v).choose (hBI v).choose_spec.choose_spec
  have hLim(v:NNReal):Tendsto (fun n=>∫a in U,(P n v a)^2-C n v a∂μ) atTop (𝓝 (∫a in U,(N v a)^2-B v a∂μ)):=by
    have H:=(hSquare v).sub (hBracket v)
    rw [←integral_sub ((memLp_two_iff_integrable_sq (hNL v).aestronglyMeasurable).mp (hNL v)).integrableOn (memLp_one_iff_integrable.mp (hBI v).choose).integrableOn] at H
    apply H.congr
    intro n
    exact (integral_sub ((memLp_two_iff_integrable_sq (hPL n v).aestronglyMeasurable).mp (hPL n v)).integrableOn (memLp_one_iff_integrable.mp ((hBI v).choose_spec.choose n)).integrableOn).symm
  apply tendsto_nhds_unique (hLim t)
  apply (hLim s).congr
  intro n
  exact ((actualRankCorrectedCylinderBracket_martingale S hS ρ hρ hρ1 p hp hpos (R n) L (hR n).1 hL hZ (F n) (hR n).2).2.2 s t hst U hU).symm
#print axioms rankCompletedSquareMartingale
end
end ASEP1D
