import LondonActualPhysicalNeutralCrossReduction
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [DecidableEq G]
variable {T:G→Type*} [∀g,Fintype (T g)] [∀g,DecidableEq (T g)]

def londonFullNeutralCross (y:S→E)(φ τ:S→E→ℝ)(i j:S):ℝ:=
  ∫p:E×E,((φ i p.1)^2+τ i p.1)*((φ j p.2)^2+τ j p.2)*londonNeutralPairPotential (y j-y i) p.1 p.2 ∂μ.prod μ

/-- The complete cross-group interaction estimate for actual hydrogen
cutoff site references and normalized correlated group marginals.
Unlike the former signed-only estimate, the baseline neutral
reference, both mixed terms and the unwanted nuclear mass terms of
the signed-signed pair are now derived to cancel exactly. Actual
ground normalization and physical second-moment bounds are obtained
from the genuine cutoff, not additional inputs. -/
theorem actual_london_correlated_full_neutral_cross_energy
    (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0):
    ∃R0:ℝ,0<R0 ∧
    ∀(y:S→E)(g:S→G)(R:ℝ), R0≤R→
    (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
    ∀(ψ:(g:G)→T g→E→E→ℝ),
    (∀g p,MemLp (fun z:E×E=>ψ g p z.1 z.2) 2 (μ.prod μ))→
    (∀g p x z,ψ g p (-x) z= -ψ g p x z)→(∀g p x z,ψ g p x (-z)= -ψ g p x z)→
    ∀(L K:ℝ),0≤L→0≤K→L≤R/10→
    (∀g p x z,L≤‖x‖→ψ g p x z=0)→(∀g p x z,L≤‖z‖→ψ g p x z=0)→
    (∀g p,(∫z:E×E,(ψ g p z.1 z.2)^2 ∂μ.prod μ)≤K)→
    ∀(a b:(g:G)→T g→S),
    (∀g p,a g p≠b g p)→
    (∀g p q,p≠q→({a g p,b g p}:Finset S)≠{a g q,b g q})→
    (∀q p,g (a q p)=q∧g (b q p)=q)→
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (londonNearestDist y i)
    let τ:=fun i:S=>londonCorrelatedSignedMarginal μ φ (ψ (g i)) (a (g i)) (b (g i)) (fun i j=>dist (y i) (y j)) i
    let A:=K*(L^2+6)
    (∀i j:S,i≠j→Integrable
      (fun p:E×E=>((φ i p.1)^2+τ i p.1)*((φ j p.2)^2+τ j p.2)*londonNeutralPairPotential (y j-y i) p.1 p.2)
       (μ.prod μ)) ∧
    |(1/2:ℝ)*(∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      londonFullNeutralCross μ y φ τ i j)|≤
      (6528:ℝ)*A^2*6291456*(R^11)⁻¹*londonWeight (fun i j=>dist (y i) (y j)):=by
  obtain ⟨R0,hR0,hMoment⟩:=actual_london_cutoff_physical_second_moment μ hDim χ hχ hχ0 hχ1 hχin hχout
  refine ⟨R0,hR0,?_⟩
  intro y g R hRle hOther hSep ψ hψ hL hRt L K hLp hK hLsmall hSuppL hSuppR hψMom a b hpair hUnique hGroup φ τ A
  have hR:0<R:=hR0.trans_le hRle
  have hNd:=actual_london_nearest_distance y hOther hR hSep
  have hs:∀i,0<londonNearestDist y i:=fun i=>hR.trans_le (hNd i).1
  have hCut:=fun i:S=>actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)
  have hφcont:∀i,Continuous (φ i):=by
    intro i; unfold φ londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw; fun_prop
  have hφ:∀i,MemLp (φ i) 2 μ:=fun i=>(memLp_two_iff_integrable_sq (hφcont i).aestronglyMeasurable).2 (hCut i).2.1.1
  have hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1:=fun i=>(hCut i).2.1.2
  have he:∀i x,φ i (-x)=φ i x:=fun i x=>(hCut i).2.2.1 _ _ (norm_neg _)
  have hφSupp:∀i x,londonNearestDist y i/10≤‖x‖→φ i x=0:=fun i=>(hCut i).2.2.2
  have hφMom:∀i,Integrable (fun x:E=>‖x‖^2*(φ i x)^2) μ∧(∫x:E,‖x‖^2*(φ i x)^2 ∂μ)≤6:=
    fun i=>hMoment _ (hRle.trans (hNd i).1)
  let r:=fun i j:S=>dist (y i) (y j)
  have hA:0≤A:=by unfold A; positivity
  have hMarg:=fun i:S=>actual_london_correlated_signed_marginal μ φ hφ hNorm he (ψ (g i)) (hψ (g i)) (hL (g i)) (hRt (g i))
    (a (g i)) (b (g i)) (hpair (g i)) (hUnique (g i)) r i
  have hMom:∀i:S,Integrable (fun x:E=>‖x‖^2*|τ i x|) μ∧(∫x:E,‖x‖^2*|τ i x| ∂μ)≤A*londonInternalPairRow y g i:=by
    intro i
    have H:=actual_london_correlated_marginal_second_moment μ φ hφ hNorm he (by norm_num:0≤(6:ℝ)) hφMom
      (ψ (g i)) (hψ (g i)) (hL (g i)) (hRt (g i)) hLp hK (hSuppL (g i)) (hSuppR (g i)) (hψMom (g i))
      (a (g i)) (b (g i)) (hpair (g i)) (hUnique (g i)) r i
    have Hrow:=actual_london_incident_pair_row y g (a (g i)) (b (g i)) (hpair (g i)) (hUnique (g i))
      (fun p=>(hGroup (g i) p).1.trans (hGroup (g i) p).2.symm) i
    exact ⟨H.1,H.2.trans (mul_le_mul_of_nonneg_left Hrow hA)⟩
  have hSupp:∀i x,londonNearestDist y i/10≤‖x‖→τ i x=0:=by
    intro i
    have HS:L≤londonNearestDist y i/10:=by linarith only [hLsmall,(hNd i).1]
    exact actual_london_correlated_signed_marginal_support μ φ (ψ (g i)) (a (g i)) (b (g i)) r i
      (hφSupp i)
      (fun p x z H=>hSuppL (g i) p x z (HS.trans H))
      (fun p x z H=>hSuppR (g i) p x z (HS.trans H))
  have hBudget:=actual_london_physical_signed_cross_group_energy μ hDim y g hR hOther hSep τ
    (fun i=>(hMarg i).1) (fun i=>(hMarg i).2.2.1) (fun i=>(hMarg i).2.1) hSupp hA hMom
  have hPair:∀i j:S,i≠j→Integrable
      (fun p:E×E=>((φ i p.1)^2+τ i p.1)*((φ j p.2)^2+τ j p.2)*londonNeutralPairPotential (y j-y i) p.1 p.2)
       (μ.prod μ) ∧ londonFullNeutralCross μ y φ τ i j=londonSignedCrossInteraction μ y τ i j:=by
    intro i j hij
    have hi:londonNearestDist y i≤‖y j-y i‖:=by rw [←dist_eq_norm,dist_comm]; exact (hNd i).2.1 j hij.symm
    have hj:londonNearestDist y j≤‖y j-y i‖:=by rw [←dist_eq_norm]; exact (hNd j).2.1 i hij
    exact actual_london_neutral_cross_reduces_to_signed_coulomb μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out
      (hs i) (hs j) (y j-y i) hi hj (τ i) (τ j)
      (hMarg i).1 (hMarg j).1 (hMarg i).2.1 (hMarg j).2.1
      (fun x hx=>hSupp i x (by linarith)) (fun x hx=>hSupp j x (by linarith))
  refine ⟨fun i j hij=>(hPair i j hij).1,?_⟩
  have heq:(∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),londonFullNeutralCross μ y φ τ i j)=
      ∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),londonSignedCrossInteraction μ y τ i j:=by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact (hPair i j (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm).2
  rw [heq]
  exact hBudget.2

#print axioms actual_london_correlated_full_neutral_cross_energy
end
end LondonLower
