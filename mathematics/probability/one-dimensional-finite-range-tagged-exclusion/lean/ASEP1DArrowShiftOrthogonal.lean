import ASEP1DCountableProductIsometry
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
abbrev LineArrowProductL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ):=Lp ℝ 2 (lineArrowProductMeasure ρ hρ hρ1 S)
def arrowProductEmbedding (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ):LineJumpL2 ρ hρ hρ1 S→ₗᵢ[ℝ]LineArrowProductL2 ρ hρ hρ1 S:=
  countableProductL2Isometry (palmMeasure ρ hρ hρ1)
def arrowProductShiftHilbert (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (j:ℤ):LineArrowProductL2 ρ hρ hρ1 S→ₗᵢ[ℝ]LineArrowProductL2 ρ hρ hρ1 S:=
  Lp.compMeasurePreservingₗᵢ ℝ _ (orderArrowProductShift_preserving ρ hρ hρ1 S j)
theorem arrowProductShift_singleAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (j:ℤ) (e:S×ℤ) (x:LineL2 ρ hρ hρ1):
    ∀ᵐq∂lineArrowProductMeasure ρ hρ hρ1 S,
      arrowProductShiftHilbert ρ hρ hρ1 S j (arrowProductEmbedding ρ hρ hρ1 S (lp.single 2 e x)) q=
      (lp.single (E:=fun _:S×ℤ=>LineL2 ρ hρ hρ1) 2 e x) (q.1.1,q.1.2-orderPosition q.2 j) (orderReroot q.2 j):=by
  let μ:=lineArrowProductMeasure ρ hρ hρ1 S
  let X:=arrowProductEmbedding ρ hρ hρ1 S (lp.single 2 e x)
  let P:=orderArrowProductShift_preserving ρ hρ hρ1 S j
  have h1:=Lp.coeFn_compMeasurePreserving X P
  have h2: ((X):LineArrowProduct S→ℝ)=ᵐ[μ](fun q=> (lp.single (E:=fun _:S×ℤ=>LineL2 ρ hρ hρ1) 2 e x) q.1 q.2):=countableProductL2_ae (palmMeasure ρ hρ hρ1) (lp.single (E:=fun _:S×ℤ=>LineL2 ρ hρ hρ1) 2 e x)
  exact h1.trans (h2.comp_tendsto P.quasiMeasurePreserving.tendsto_ae)
theorem arrowProductShift_singleOrthogonal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (i j:ℤ) (hij:i≠j) (e:S×ℤ) (x:LineL2 ρ hρ hρ1):
    inner ℝ (arrowProductShiftHilbert ρ hρ hρ1 S i (arrowProductEmbedding ρ hρ hρ1 S (lp.single 2 e x)))
        (arrowProductShiftHilbert ρ hρ hρ1 S j (arrowProductEmbedding ρ hρ hρ1 S (lp.single 2 e x)))=0:=by
  let μ:=lineArrowProductMeasure ρ hρ hρ1 S
  have h0:∀ᵐη∂palmMeasure ρ hρ hρ1,(0:LineL2 ρ hρ hρ1) η=0:=Lp.coeFn_zero _ _ _
  have h0i:∀ᵐq∂μ,(0:LineL2 ρ hρ hρ1) (orderReroot q.2 i)=0:=
    ((orderRerootMP ρ hρ hρ1 i).quasiMeasurePreserving.tendsto_ae.eventually h0).filter_mono Measure.quasiMeasurePreserving_snd.tendsto_ae
  have h0j:∀ᵐq∂μ,(0:LineL2 ρ hρ hρ1) (orderReroot q.2 j)=0:=
    ((orderRerootMP ρ hρ hρ1 j).quasiMeasurePreserving.tendsto_ae.eventually h0).filter_mono Measure.quasiMeasurePreserving_snd.tendsto_ae
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [arrowProductShift_singleAE ρ hρ hρ1 S i e x,arrowProductShift_singleAE ρ hρ hρ1 S j e x,h0i,h0j] with q hi hj ei ej
  rw [hi,hj,lp.single_apply,lp.single_apply]
  by_cases h:(q.1.1,q.1.2-orderPosition q.2 i)=e
  · have h':(q.1.1,q.1.2-orderPosition q.2 j)≠e:=by
      intro H
      have E: q.1.2-orderPosition q.2 i=q.1.2-orderPosition q.2 j:=congrArg Prod.snd (h.trans H.symm)
      exact hij ((orderPosition_strictMono q.2).injective (by omega))
    rw [Pi.single_eq_of_ne h',ej]
    simp
  · rw [Pi.single_eq_of_ne h,ei]
    simp
#print axioms arrowProductShift_singleAE
#print axioms arrowProductShift_singleOrthogonal
end
end ASEP1D
