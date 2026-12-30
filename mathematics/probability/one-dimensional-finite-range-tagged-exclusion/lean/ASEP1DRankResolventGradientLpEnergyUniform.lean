import ASEP1DReadyGlobalPower
import ASEP1DRankResolventShiftUniformEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem actualRankResolvent_gradientLpEnergyUniform (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃A D:ℝ,0≤A∧0≤D∧∀lam:ℝ,0<lam→lam≤1→
      ∃u J:LineL2 ρ hρ hρ1,
        (u,lam•u-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
          (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
        (u,lam•u-(J-orderRerootHilbert ρ hρ hρ1 (-1) J))∈
          (lineGeneratorGraph false S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
        lam*‖u‖^2≤2*rankDualEnergyConstant S p L/δ∧
        -inner ℝ u (lam•u-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))≤2*rankDualEnergyConstant S p L/δ∧
        -inner ℝ u (lam•u-(J-orderRerootHilbert ρ hρ hρ1 (-1) J))≤(2*δ+2*restoreEnergyConstant S p L)*(2*rankDualEnergyConstant S p L/δ)/δ∧
        ‖J‖≤‖actualRankFluxToLp ρ hρ hρ1 S p 0‖+Real.sqrt (8*rankFluxConstantB S p L*rankDualEnergyConstant S p L/δ^2)∧
        ∀r:ℝ,1<r→ r<2→
          (∫⁻η,‖(orderRerootHilbert ρ hρ hρ1 1 u-u) η‖ₑ^r∂palmMeasure ρ hρ hρ1)≤readyGlobalPowerBound ρ A D r∧
          readyGlobalPowerBound ρ A D r≠⊤:=by
  let Q:=2*L.natAbs+1
  have hQ:2*L<(Q:ℤ):=by unfold Q;omega
  have hQ1:1≤Q:=by unfold Q;omega
  have h1:(1:ℤ)∈S:=hS (by simp)
  have hp1:0<p 1:=hδ.trans_le (hP 1 (by simp))
  let m:=∑z∈S,p z*(z:ℝ)
  have hm0:0< |m|:=abs_pos.mpr hm
  let V:=anchorReadyGeneratorBound S p Q L
  have hV:0≤V:=by unfold V anchorReadyGeneratorBound;positivity
  let h:NNReal:=⟨1/(2*(V+1)),by positivity⟩
  have hh:0<h:=by change 0<1/(2*(V+1));positivity
  have hsmall:anchorReadyGeneratorBound S p Q L*(h:ℝ)≤1/2:=by
    change V*(1/(2*(V+1)))≤1/2
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith
  let a:NNReal:=⟨12/p 1+4/ |m|+1,by positivity⟩
  have ha:0<a:=by change 0<12/p 1+4/ |m|+1;positivity
  have ha1:12≤p 1*(a:ℝ):=by
    change 12≤p 1*(12/p 1+4/ |m|+1)
    rw [mul_add,mul_add,mul_div_cancel₀ _ hp1.ne']
    nlinarith only [mul_nonneg hp1.le (show 0≤4/ |m| by positivity),hp1.le]
  have ha2:4≤ |m| *(a:ℝ):=by
    change 4≤ |m| *(12/p 1+4/ |m|+1)
    rw [mul_add,mul_add,mul_div_cancel₀ _ hm0.ne']
    nlinarith only [mul_nonneg hm0.le (show 0≤12/p 1 by positivity),hm0.le]
  obtain ⟨A,B,C,hA,hB,hC,hU⟩:=actualRankResolvent_shiftUniformEnergy ρ hρ hρ1 S p hp δ hδ hS hP hS0 L hL hZ hpos (Q:ℤ) (by positivity)
  let D:=readyPolynomialConstant a h A B C
  have hD:0≤D:=by unfold D readyPolynomialConstant;positivity
  refine ⟨A,D,hA,hD,fun lam hlam hlam1=>?_⟩
  obtain ⟨u,J,hu,hJ,hAweight,hBC,hMass,hEnergy,hForm,hJb⟩:=hU lam hlam hlam1
  let d:=orderRerootHilbert ρ hρ hρ1 1 u-u
  have hS':∀N≥Q,(∫η in largeGapStratum N,(d η)^2∂palmMeasure ρ hρ hρ1)≤D*((N:ℝ)+1)^6∧
      (∫η in (if 0<m then rightFrontStratum Q N (2*N+1) else leftFrontStratum Q N (2*N+1)),(d η)^2∂palmMeasure ρ hρ hρ1)≤D*((N:ℝ)+1)^6:=
      readyPolynomialStrata_energy S hS0 ρ hρ hρ1 p hp hpos h1 hp1 L hL hZ Q hQ a h ha hh hsmall ha1 ha2 d A B C hA hB hC hAweight hBC
  refine ⟨u,J,hu,hJ,hMass,hEnergy,hForm,hJb,fun r hr hr2=>⟨?_,readyGlobalPowerBound_finite ρ A D r hρ hρ1 hA hD (by linarith) hr2⟩⟩
  let dir:Bool:=decide (0<m)
  have hStrata:∀N≥Q,(∫η in largeGapStratum N,(d η)^2∂palmMeasure ρ hρ hρ1)≤D*((N:ℝ)+1)^6∧
      (∫η in (if dir then rightFrontStratum Q N (2*N+1) else leftFrontStratum Q N (2*N+1)),(d η)^2∂palmMeasure ρ hρ hρ1)≤D*((N:ℝ)+1)^6:=by
    intro N hN
    by_cases hm':0<m <;> simpa [dir,hm'] using hS' N hN
  exact readyGlobalPower_uniform ρ hρ hρ1 Q hQ1 dir d A D r hA hD (by linarith) hr2 hAweight hStrata
#print axioms actualRankResolvent_gradientLpEnergyUniform
end
end ASEP1D
