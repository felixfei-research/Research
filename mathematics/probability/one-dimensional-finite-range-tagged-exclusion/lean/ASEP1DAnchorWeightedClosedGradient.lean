import ASEP1DAmbientGraphShiftClosed
import ASEPActualPalmMarkedL2SetSquareLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineAnchorWeighted_closedGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (K:ℤ) (hK:0≤K) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph true S hS0 p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    δ*(∫η in anchorVacancySet K,((orderRerootHilbert ρ hρ hρ1 1 a.1-a.1) η)^2 ∂palmMeasure ρ hρ hρ1)≤
      localAnchorRateConstant K (2*K.natAbs+1)*(-2*inner ℝ a.1 a.2):=by
  let μ:=palmMeasure ρ hρ hρ1
  let T:=orderRerootHilbert ρ hρ hρ1 1
  let V:=lineCylinderToLp ρ hρ hρ1
  let M:=lineGeneratorLinear true S hS0 p hp L hL hZ
  let A:=anchorVacancySet K
  let c:=localAnchorRateConstant K (2*K.natAbs+1)
  obtain ⟨F,hF⟩:=lineGraphCylinderApproximation true S hS0 ρ hρ hρ1 p hp L hL hZ a ha
  have hV:Tendsto (fun n=>V (F n)) atTop (𝓝 a.1):=continuous_fst.continuousAt.tendsto.comp hF
  have hM:Tendsto (fun n=>V (M (F n))) atTop (𝓝 a.2):=continuous_snd.continuousAt.tendsto.comp hF
  have hD:Tendsto (fun n=>T (V (F n))-V (F n)) atTop (𝓝 (T a.1-a.1)):=(T.continuous.continuousAt.tendsto.comp hV).sub hV
  let D:=fun n=>T (V (F n))-V (F n)
  let d:=T a.1-a.1
  have hD':Tendsto (fun n=>(Lp.memLp (D n)).toLp (D n)) atTop (𝓝 ((Lp.memLp d).toLp d)):=by simpa only [Lp.toLp_coeFn] using hD
  have hI:=actualPalmL2SetSquareLimit μ A (anchorVacancySet_measurable K) (fun n η=>D n η) (fun n=>Lp.memLp (D n)) (fun η=>d η) (Lp.memLp d) hD'
  have hBound(n:ℕ):δ*(∫η in A,(D n η)^2 ∂μ)≤c*(-2*inner ℝ (V (F n)) (V (M (F n)))):=by
    obtain ⟨hM',⟨C,hC⟩,_⟩:=(F n).2
    have H:=localAnchorVacancy_energy ρ hρ hρ1 S p hp δ hδ hS hP K hK (F n).1 hM' C hC
    have hF0:((V (F n)):_→ℝ)=ᵐ[μ](F n).1:=MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (F n))
    have hT0:((T (V (F n))):_→ℝ)=ᵐ[μ](fun η=>(V (F n)) (orderReroot η 1)):=Lp.coeFn_compMeasurePreserving _ (orderRerootMP ρ hρ hρ1 1)
    have hT1:(fun η=>(V (F n)) (orderReroot η 1))=ᵐ[μ](fun η=>(F n).1 (orderReroot η 1)):=hF0.comp_tendsto (orderRerootMP ρ hρ hρ1 1).quasiMeasurePreserving.tendsto_ae
    have he:(fun η=>(D n η)^2)=ᵐ[μ]adjacentAnchorCost (F n).1:=by
      filter_upwards [Lp.coeFn_sub (T (V (F n))) (V (F n)),hF0,hT0,hT1] with η h1 h2 h3 h4
      change ((T (V (F n))-V (F n)) η)^2=_
      rw [h1]
      change ((T (V (F n))) η-(V (F n)) η)^2=_
      rw [h2,h3,h4]
      rfl
    rw [integral_congr_ae (ae_restrict_of_ae he)]
    exact H.trans (mul_le_mul_of_nonneg_left (lineMarkedGeneratorEnergy_dominates S hS0 ρ hρ hρ1 p hp hpos L _ hL hZ (F n)) (localAnchorRateConstant_nonneg _ _))
  have hlim1:Tendsto (fun n=>δ*(∫η in A,(D n η)^2 ∂μ)) atTop (𝓝 (δ*(∫η in A,(d η)^2 ∂μ))):=tendsto_const_nhds.mul hI
  have hlim2:Tendsto (fun n=>c*(-2*inner ℝ (V (F n)) (V (M (F n))))) atTop (𝓝 (c*(-2*inner ℝ a.1 a.2))):=tendsto_const_nhds.mul (tendsto_const_nhds.mul (hV.inner hM))
  exact le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hBound)
#print axioms lineAnchorWeighted_closedGraph
end
end ASEP1D
