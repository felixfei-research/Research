import ASEP1DBulkRankCrossSet
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def tagDirectionDrift (z:ℤ) (η:ℤ→Bool):ℝ:=if η (squeeze z)=false then (relTagRankIncrement η z:ℝ) else 0
def bulkDirectionDrift (z:ℤ) (η:ℤ→Bool):ℝ:=
  ∑a∈rankBulkSites z,if bulkGate z a η then (relBulkRankIncrement a z:ℝ) else 0
theorem tagDir_pair_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:ℤ) (hz:z≠0) (r:ℤ) (hr:r∈tagBetween z):
    Integrable (pairIndicator (squeeze r) (squeeze z)) (palmMeasure ρ hρ hρ1):=by
  have he:=tagBetween_nonzero z r hr
  exact pairIndicator_integrable ρ hρ hρ1 _ _ (distinct_squeeze he.1 hz he.2)
theorem bulkDir_pair_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:ℤ) (hz:z≠0) (a:ℤ) (ha:a∈bulkCrossSet z):
    Integrable (pairIndicator (squeeze a) (squeeze (a+z))) (palmMeasure ρ hρ hρ1):=by
  obtain ⟨h1,h2,h3⟩:=(bulkCrossSet_iff z a).mp ha
  exact pairIndicator_integrable ρ hρ hρ1 _ _ (distinct_squeeze h1 h2 (by omega))
theorem tagDir_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:ℤ) (hz:z≠0):
    Integrable (tagDirectionDrift z) (palmMeasure ρ hρ hρ1):=by
  have he:tagDirectionDrift z=fun η=>orientation z*∑r∈tagBetween z,pairIndicator (squeeze r) (squeeze z) η:=by funext η;exact tagDrift_term_eq z η
  rw [he]
  exact (integrable_finset_sum _ (fun r hr=>tagDir_pair_integrable ρ hρ hρ1 z hz r hr)).const_mul _
theorem bulkDir_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:ℤ) (hz:z≠0):
    Integrable (bulkDirectionDrift z) (palmMeasure ρ hρ hρ1):=by
  have he:bulkDirectionDrift z=fun η=> -orientation z*∑a∈bulkCrossSet z,pairIndicator (squeeze a) (squeeze (a+z)) η:=by funext η;exact bulkDrift_direction_eq z η
  rw [he]
  exact (integrable_finset_sum _ (fun r hr=>bulkDir_pair_integrable ρ hρ hρ1 z hz r hr)).const_mul _
theorem tagDirectionMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:ℤ) (hz:z≠0):
    (∫η,tagDirectionDrift z η ∂palmMeasure ρ hρ hρ1)=orientation z*(tagBetween z).card*(ρ*(1-ρ)):=by
  have he:tagDirectionDrift z=fun η=>orientation z*∑r∈tagBetween z,pairIndicator (squeeze r) (squeeze z) η:=by funext η;exact tagDrift_term_eq z η
  rw [he,integral_const_mul,integral_finset_sum _ (fun r hr=>tagDir_pair_integrable ρ hρ hρ1 z hz r hr)]
  have H:(∑r∈tagBetween z,∫η,pairIndicator (squeeze r) (squeeze z) η ∂palmMeasure ρ hρ hρ1)=∑_r∈tagBetween z,ρ*(1-ρ):=by
    apply Finset.sum_congr rfl
    intro r hr
    have h:=tagBetween_nonzero z r hr
    exact pairIndicator_mean ρ hρ hρ1 _ _ (distinct_squeeze h.1 hz h.2)
  rw [H,Finset.sum_const,nsmul_eq_mul];ring
theorem bulkDirectionMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:ℤ) (hz:z≠0):
    (∫η,bulkDirectionDrift z η ∂palmMeasure ρ hρ hρ1)= -orientation z*(tagBetween z).card*(ρ*(1-ρ)):=by
  have he:bulkDirectionDrift z=fun η=> -orientation z*∑a∈bulkCrossSet z,pairIndicator (squeeze a) (squeeze (a+z)) η:=by funext η;exact bulkDrift_direction_eq z η
  rw [he,integral_const_mul,integral_finset_sum _ (fun r hr=>bulkDir_pair_integrable ρ hρ hρ1 z hz r hr)]
  have H:(∑r∈bulkCrossSet z,∫η,pairIndicator (squeeze r) (squeeze (r+z)) η ∂palmMeasure ρ hρ hρ1)=∑_r∈bulkCrossSet z,ρ*(1-ρ):=by
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hr1,hr2,hr3⟩:=(bulkCrossSet_iff z r).mp hr
    exact pairIndicator_mean ρ hρ hρ1 _ _ (distinct_squeeze hr1 hr2 (by omega))
  rw [H,Finset.sum_const,nsmul_eq_mul,bulkCross_card];ring
theorem rankDrift_zeroMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ):
    (∫η,rankDrift S p η ∂palmMeasure ρ hρ hρ1)=0:=by
  have he:rankDrift S p=fun η=>∑z∈S,p z*(tagDirectionDrift z η+bulkDirectionDrift z η):=by
    funext η
    unfold rankDrift rankTagDrift rankBulkDrift tagDirectionDrift bulkDirectionDrift
    simp_rw [mul_add,Finset.sum_add_distrib]
  rw [he,integral_finset_sum]
  · apply Finset.sum_eq_zero
    intro z hzS
    have hz:z≠0:=fun h=>hS (h▸hzS)
    rw [integral_const_mul,integral_add (tagDir_integrable ρ hρ hρ1 z hz) (bulkDir_integrable ρ hρ hρ1 z hz),tagDirectionMean ρ hρ hρ1 z hz,bulkDirectionMean ρ hρ hρ1 z hz]
    ring
  · intro z hzS
    have hz:z≠0:=fun h=>hS (h▸hzS)
    exact ((tagDir_integrable ρ hρ hρ1 z hz).add (bulkDir_integrable ρ hρ hρ1 z hz)).const_mul _
#print axioms tagDir_pair_integrable
#print axioms bulkDir_pair_integrable
#print axioms tagDir_integrable
#print axioms bulkDir_integrable
#print axioms tagDirectionMean
#print axioms bulkDirectionMean
#print axioms rankDrift_zeroMean
end
end ASEP1D
