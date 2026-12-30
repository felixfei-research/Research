import ASEP1DAmbientGraphGradientAE
import ASEP1DWeakGradientMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2300000
theorem ambientGradient_productAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→LineCylinderSpace) (u:LineL2 ρ hρ hρ1) (j:LineJumpL2 ρ hρ hρ1 S)
    (hF:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)) atTop (𝓝 u))
    (hJ:Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)):
    ∀ᵐq∂lineArrowProductMeasure ρ hρ hρ1 S,
      arrowProductEmbedding ρ hρ hρ1 S j q=Real.sqrt (p q.1.1)*(u (orderArrowUpdate q.2 q.1.2 q.1.1)-u q.2):=by
  have H:∀ᵐη∂palmMeasure ρ hρ hρ1,∀e:S×ℤ,j e η=Real.sqrt (p e.1)*(u (orderArrowUpdate η e.2 e.1)-u η):=
    ae_all_iff.mpr (ambientGradient_coordinateAE ρ hρ hρ1 S hS p L hZ F u j hF hJ)
  have E:∀ᵐq∂lineArrowProductMeasure ρ hρ hρ1 S,∀e:S×ℤ,j e q.2=Real.sqrt (p e.1)*(u (orderArrowUpdate q.2 e.2 e.1)-u q.2):=Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually H
  filter_upwards [countableProductL2_ae (palmMeasure ρ hρ hρ1) j,E] with q hq he
  exact hq.trans (he q.1)
theorem ambientGraphGradient_shift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (k:ℤ) (F G:ℕ→LineCylinderSpace) (u:LineL2 ρ hρ hρ1) (j j':LineJumpL2 ρ hρ hρ1 S)
    (hF:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)) atTop (𝓝 u))
    (hG:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (G n)) atTop (𝓝 (orderRerootHilbert ρ hρ hρ1 k u)))
    (hJ:Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (hJ':Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (G n)) atTop (𝓝 j')):
    arrowProductEmbedding ρ hρ hρ1 S j'=arrowProductShiftHilbert ρ hρ hρ1 S k (arrowProductEmbedding ρ hρ hρ1 S j):=by
  let μ:=lineArrowProductMeasure ρ hρ hρ1 S
  let P:=orderArrowProductShift_preserving ρ hρ hρ1 S k
  let T:=orderRerootHilbert ρ hρ hρ1 k
  let v:=arrowProductEmbedding ρ hρ hρ1 S j
  have h1:∀ᵐq∂μ,v q=Real.sqrt (p q.1.1)*(u (orderArrowUpdate q.2 q.1.2 q.1.1)-u q.2):=ambientGradient_productAE ρ hρ hρ1 S hS p L hZ F u j hF hJ
  have h2:∀ᵐq∂μ,arrowProductShiftHilbert ρ hρ hρ1 S k v q=v (orderArrowProductShift S k q):=Lp.coeFn_compMeasurePreserving v P
  have h3:∀ᵐq∂μ,v (orderArrowProductShift S k q)=Real.sqrt (p q.1.1)*(u (orderArrowUpdate (orderReroot q.2 k) (q.1.2-orderPosition q.2 k) q.1.1)-u (orderReroot q.2 k)):=
    P.quasiMeasurePreserving.tendsto_ae.eventually h1
  have h4:∀ᵐq∂μ,arrowProductEmbedding ρ hρ hρ1 S j' q=Real.sqrt (p q.1.1)*(T u (orderArrowUpdate q.2 q.1.2 q.1.1)-T u q.2):=ambientGradient_productAE ρ hρ hρ1 S hS p L hZ G (T u) j' hG hJ'
  have h5:∀ᵐη∂palmMeasure ρ hρ hρ1,T u η=u (orderReroot η k):=orderRerootHilbert_ae ρ hρ hρ1 k u
  have h6:∀ᵐη∂palmMeasure ρ hρ hρ1,∀e:S×ℤ,T u (orderArrowUpdate η e.2 e.1)=u (orderReroot (orderArrowUpdate η e.2 e.1) k):=ae_all_iff.mpr fun e=>(orderArrowUpdate_QMP ρ hρ hρ1 e.2 e.1).tendsto_ae.eventually h5
  have h7:∀ᵐq∂μ,T u q.2=u (orderReroot q.2 k):=Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h5
  have h8:∀ᵐq∂μ,∀e:S×ℤ,T u (orderArrowUpdate q.2 e.2 e.1)=u (orderReroot (orderArrowUpdate q.2 e.2 e.1) k):=Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h6
  have h9:∀ᵐq∂μ,labTwoSided q.2:=Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually ((ae_rightOccupied ρ hρ hρ1).and (ae_leftOccupied ρ hρ hρ1))
  apply Lp.ext
  filter_upwards [h2,h3,h4,h7,h8,h9] with q hq2 hq3 hq4 hq7 hq8 hq9
  change arrowProductEmbedding ρ hρ hρ1 S j' q=arrowProductShiftHilbert ρ hρ hρ1 S k v q
  rw [hq2,hq3,hq4,hq7,hq8 q.1,orderArrowUpdate_reroot _ hq9]
#print axioms ambientGradient_productAE
#print axioms ambientGraphGradient_shift
end
end ASEP1D
