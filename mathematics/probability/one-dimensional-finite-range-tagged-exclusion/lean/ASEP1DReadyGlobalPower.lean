import ASEP1DReadyGeometricSummability
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def readyGlobalPowerBound (ρ A D r:ℝ):ENNReal:=
  ENNReal.ofReal A^(r/2)+
    ((∑'n:ℕ,ENNReal.ofReal (D*((n:ℝ)+1)^6)^(r/2)*ENNReal.ofReal ((1-ρ)^n)^(1-r/2))+
      (∑'n:ℕ,ENNReal.ofReal (D*((n:ℝ)+1)^6)^(r/2)*ENNReal.ofReal (ρ^n)^(1-r/2)))
theorem readyGlobalPowerBound_finite (ρ A D r:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (hA:0≤A) (hD:0≤D) (hr:0<r) (hr2:r<2):
    readyGlobalPowerBound ρ A D r≠⊤:=by
  unfold readyGlobalPowerBound
  exact ENNReal.add_ne_top.mpr ⟨(ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne,ENNReal.add_ne_top.mpr ⟨polynomialGeometricPower_tsum_ne_top (1-ρ) (by linarith) (by linarith) D hD r hr hr2,polynomialGeometricPower_tsum_ne_top ρ hρ hρ1 D hD r hr hr2⟩⟩
theorem readyGlobalPower_uniform (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (Q:ℕ) (hQ:1≤Q) (dir:Bool)
    (d:LineL2 ρ hρ hρ1) (A D r:ℝ) (hA0:0≤A) (hD:0≤D) (hr:0<r) (hr2:r<2)
    (hA:(∫η in anchorVacancySet (Q:ℤ),(d η)^2∂palmMeasure ρ hρ hρ1)≤A)
    (hStrata:∀N≥Q,(∫η in largeGapStratum N,(d η)^2∂palmMeasure ρ hρ hρ1)≤D*((N:ℝ)+1)^6∧
      (∫η in (if dir then rightFrontStratum Q N (2*N+1) else leftFrontStratum Q N (2*N+1)),(d η)^2∂palmMeasure ρ hρ hρ1)≤D*((N:ℝ)+1)^6):
    (∫⁻η,‖d η‖ₑ^r∂palmMeasure ρ hρ hρ1)≤readyGlobalPowerBound ρ A D r:=by
  let μ:=palmMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=palmMeasure_probability ρ hρ hρ1
  let E:=anchorReadySet Q
  let G:=fun n:ℕ=>if Q≤n then largeGapStratum n else ∅
  let H:=fun n:ℕ=>if Q≤n then (if dir then rightFrontStratum Q n (2*n+1) else leftFrontStratum Q n (2*n+1)) else ∅
  let f:=fun η:ℤ→Bool=>‖d η‖ₑ^r
  let g:=fun n:ℕ=>ENNReal.ofReal (D*((n:ℝ)+1)^6)^(r/2)*ENNReal.ofReal ((1-ρ)^n)^(1-r/2)
  let h:=fun n:ℕ=>ENNReal.ofReal (D*((n:ℝ)+1)^6)^(r/2)*ENNReal.ofReal (ρ^n)^(1-r/2)
  have hCover:∀ᵐη∂μ,η∈E∪((⋃n:ℕ,G n)∪⋃n:ℕ,H n):=by
    filter_upwards [readyStrata_coverAE ρ hρ hρ1 Q hQ dir] with η hη
    rcases hη with hη|⟨n,hn,hη⟩|⟨n,hn,hη⟩
    · exact Or.inl hη
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨n,by unfold G;rw [if_pos hn];exact hη⟩))
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨n,by unfold H;rw [if_pos hn];exact hη⟩))
  have hA':(∫η in E,(d η)^2∂μ)≤A:=by
    have hEq:μ.restrict E=μ.restrict (anchorVacancySet (Q:ℤ)):=by
      apply Measure.restrict_congr_set
      filter_upwards [(ae_rightOccupied ρ hρ hρ1).and (ae_leftOccupied ρ hρ hρ1)] with η hη
      exact propext (anchorReadySet_exact Q η hη)
    rw [hEq]
    exact hA
  have hE:(∫⁻η in E,f η∂μ)≤ENNReal.ofReal A^(r/2):=by
    apply (set_lintegral_power_bound μ d (Lp.memLp d) E r hr hr2 A hA0 hA').trans
    have hP:=ENNReal.rpow_le_rpow (prob_le_one (μ:=μ) (s:=E)) (by linarith:0≤1-r/2)
    rw [ENNReal.one_rpow] at hP
    exact (mul_le_mul_left' hP _).trans_eq (mul_one _)
  have hG:∀n,(∫⁻η in G n,f η∂μ)≤g n:=by
    intro n
    by_cases hn:Q≤n
    · unfold G g
      rw [if_pos hn]
      apply (set_lintegral_power_bound μ d (Lp.memLp d) (largeGapStratum n) r hr hr2 _ (by positivity) (hStrata n hn).1).trans
      exact mul_le_mul_left' (ENNReal.rpow_le_rpow (largeGapStratum_mass ρ hρ hρ1 n) (by linarith)) _
    · unfold G;rw [if_neg hn,setLIntegral_empty];exact bot_le
  have hH:∀n,(∫⁻η in H n,f η∂μ)≤h n:=by
    intro n
    by_cases hn:Q≤n
    · unfold H h
      rw [if_pos hn]
      apply (set_lintegral_power_bound μ d (Lp.memLp d) _ r hr hr2 _ (by positivity) (hStrata n hn).2).trans
      apply mul_le_mul_left'
      apply ENNReal.rpow_le_rpow _ (by linarith)
      cases dir
      · exact leftFrontStratum_mass ρ hρ hρ1 Q n (2*n+1)
      · exact rightFrontStratum_mass ρ hρ hρ1 Q n (2*n+1)
    · unfold H;rw [if_neg hn,setLIntegral_empty];exact bot_le
  change (∫⁻η,f η∂μ)≤_
  rw [←Measure.restrict_eq_self_of_ae_mem hCover]
  calc
    _≤(∫⁻η in E,f η∂μ)+(∫⁻η in (⋃n,G n)∪(⋃n,H n),f η∂μ):=lintegral_union_le f _ _
    _≤(∫⁻η in E,f η∂μ)+((∫⁻η in ⋃n,G n,f η∂μ)+(∫⁻η in ⋃n,H n,f η∂μ)):=add_le_add_left (lintegral_union_le f _ _) _
    _≤ENNReal.ofReal A^(r/2)+((∑'n,g n)+(∑'n,h n)):=add_le_add hE (add_le_add ((lintegral_iUnion_le G f).trans (ENNReal.tsum_le_tsum hG)) ((lintegral_iUnion_le H f).trans (ENNReal.tsum_le_tsum hH)))
    _=_:=rfl
#print axioms readyGlobalPowerBound_finite
#print axioms readyGlobalPower_uniform
end
end ASEP1D
