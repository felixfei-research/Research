import LondonActualSignedCoulombPairBound
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {P:Type*} [Fintype P] [DecidableEq P]
variable {G:Type*} [DecidableEq G]

include μ in
/-- The literal signed marginal of the actual group trial vanishes
outside the common support radius for the ground orbital and every
involved pair marginal. -/
theorem actual_london_correlated_signed_marginal_support
    (φ:S→E→ℝ)(ψ:P→E→E→ℝ)(a b:P→S)(r:S→S→ℝ)(k:S){L:ℝ}
    (hφ:∀x,L≤‖x‖→φ k x=0)
    (hψL:∀p x z,L≤‖x‖→ψ p x z=0)
    (hψR:∀p x z,L≤‖z‖→ψ p x z=0):
    ∀x:E,L≤‖x‖→londonCorrelatedSignedMarginal μ φ ψ a b r k x=0:=by
  intro x hx
  unfold londonCorrelatedSignedMarginal
  rw [hφ x hx]
  have H:∀p:P,londonPairRealMarginal μ (ψ p) (a p) (b p) k x=0:=by
    intro p
    unfold londonPairRealMarginal
    split_ifs <;> simp [hψL p x _ hx,hψR p _ x hx]
  simp [H]

include μ in
/-- Complete physical signed cross-group estimate, with the former
R18D per-pair interaction premise eliminated. For arbitrary finite
separated geometry, even zero-mass densities supported at their
actual nearest scale and with given physical second moment bounds
have all pair interactions integrable and satisfy the genuine
R^(-11) relative W6 budget. -/
theorem actual_london_physical_signed_cross_group_energy
    (hDim:Module.finrank ℝ E=3)(y:S→E)(g:S→G){R:ℝ}(hR:0<R)
    (hOther:∀i:S,∃j:S,j≠i)(hSep:∀i j:S,i≠j→R≤dist (y i) (y j))
    (τ:S→E→ℝ)(hτ:∀i,Integrable (τ i) μ)
    (hEven:∀i x,τ i (-x)=τ i x)(hMass:∀i,(∫x:E,τ i x ∂μ)=0)
    (hSupp:∀i x,londonNearestDist y i/10≤‖x‖→τ i x=0)
    {A:ℝ}(hA:0≤A)
    (hMom:∀i,Integrable (fun x:E=>‖x‖^2*|τ i x|) μ ∧
        (∫x:E,‖x‖^2*|τ i x| ∂μ)≤A*londonInternalPairRow y g i):
    (∀i j:S,i≠j→Integrable (fun p:E×E=>τ i p.1*τ j p.2*‖y j-y i+p.2-p.1‖⁻¹) (μ.prod μ)) ∧
    |(1/2:ℝ)*(∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      londonSignedCrossInteraction μ y τ i j)|≤
      (6528:ℝ)*A^2*6291456*(R^11)⁻¹*londonWeight (fun i j=>dist (y i) (y j)):=by
  let m:=fun i=>∫x:E,‖x‖^2*|τ i x| ∂μ
  have hm:∀i,0≤m i:=fun i=>integral_nonneg (fun _=>by positivity)
  have hNd:=actual_london_nearest_distance y hOther hR hSep
  have hPair:∀i j:S,i≠j→
    Integrable (fun p:E×E=>τ i p.1*τ j p.2*‖y j-y i+p.2-p.1‖⁻¹) (μ.prod μ) ∧
    |londonSignedCrossInteraction μ y τ i j|≤
      6528*m i*m j*(dist (y i) (y j)^5)⁻¹:=by
    intro i j hij
    have ha:0<‖y j-y i‖:=by
      rw [←dist_eq_norm,dist_comm]
      exact hR.trans_le (hSep i j hij)
    have hi:londonNearestDist y i≤‖y j-y i‖:=by rw [←dist_eq_norm,dist_comm]; exact (hNd i).2.1 j hij.symm
    have hj:londonNearestDist y j≤‖y j-y i‖:=by rw [←dist_eq_norm]; exact (hNd j).2.1 i hij
    have hSi:∀x:E,‖y j-y i‖/10≤‖x‖→τ i x=0:=by
      intro x hx; exact hSupp i x (by linarith)
    have hSj:∀x:E,‖y j-y i‖/10≤‖x‖→τ j x=0:=by
      intro x hx; exact hSupp j x (by linarith)
    have H:=actual_london_signed_coulomb_pair_fourth_bound μ (y j-y i) ha (τ i) (τ j) (hτ i) (hτ j)
      (hEven i) (hEven j) (hMass i) (hMass j) hSi hSj (hMom i).1 (hMom j).1
    refine ⟨H.1,H.2.trans_eq ?_⟩
    change 6528*(‖y j-y i‖^5)⁻¹*m i*m j=_
    rw [←dist_eq_norm,dist_comm]
    ring
  refine ⟨fun i j hij=>(hPair i j hij).1,?_⟩
  exact actual_london_cross_group_energy_budget μ hDim y g hR hSep τ m hA (by norm_num) hm (fun i=>(hMom i).2)
    (fun i j hij _=>(hPair i j hij).2)

variable {T:G→Type*} [∀g,Fintype (T g)] [∀g,DecidableEq (T g)]

/-- Actual physical correlated group signed marginals, with spectators
at the other sites normalized as in the product construction. This
is their literal cross-group Coulomb interaction, not an abstract
matrix or an assumed error term. The group labels can be the actual
bounded partition constructed in Section 2. -/
theorem actual_london_correlated_groups_cross_energy
    (hDim:Module.finrank ℝ E=3)(y:S→E)(g:S→G){R:ℝ}(hR:0<R)
    (hOther:∀i:S,∃j:S,j≠i)(hSep:∀i j:S,i≠j→R≤dist (y i) (y j))
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (he:∀i x,φ i (-x)=φ i x)
    (hφSupp:∀i x,londonNearestDist y i/10≤‖x‖→φ i x=0)
    {Gm:ℝ}(hGm:0≤Gm)
    (hφMom:∀i,Integrable (fun x:E=>‖x‖^2*(φ i x)^2) μ∧(∫x:E,‖x‖^2*(φ i x)^2 ∂μ)≤Gm)
    (ψ:(g:G)→T g→E→E→ℝ)(hψ:∀g p,MemLp (fun z:E×E=>ψ g p z.1 z.2) 2 (μ.prod μ))
    (hL:∀g p x z,ψ g p (-x) z= -ψ g p x z)(hRt:∀g p x z,ψ g p x (-z)= -ψ g p x z)
    {L K:ℝ}(hLp:0≤L)(hK:0≤K)(hLsmall:L≤R/10)
    (hSuppL:∀g p x z,L≤‖x‖→ψ g p x z=0)(hSuppR:∀g p x z,L≤‖z‖→ψ g p x z=0)
    (hψMom:∀g p,(∫z:E×E,(ψ g p z.1 z.2)^2 ∂μ.prod μ)≤K)
    (a b:(g:G)→T g→S)(hpair:∀g p,a g p≠b g p)
    (hUnique:∀g p q,p≠q→({a g p,b g p}:Finset S)≠{a g q,b g q})
    (hGroup:∀q p,g (a q p)=q∧g (b q p)=q):
    let τ:=fun i:S=>londonCorrelatedSignedMarginal μ φ (ψ (g i)) (a (g i)) (b (g i)) (fun i j=>dist (y i) (y j)) i
    let A:=K*(L^2+Gm)
    (∀i j:S,i≠j→Integrable (fun p:E×E=>τ i p.1*τ j p.2*‖y j-y i+p.2-p.1‖⁻¹) (μ.prod μ)) ∧
    |(1/2:ℝ)*(∑i,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      londonSignedCrossInteraction μ y τ i j)|≤
      (6528:ℝ)*A^2*6291456*(R^11)⁻¹*londonWeight (fun i j=>dist (y i) (y j)):=by
  let r:=fun i j:S=>dist (y i) (y j)
  let τ:=fun i:S=>londonCorrelatedSignedMarginal μ φ (ψ (g i)) (a (g i)) (b (g i)) r i
  let A:=K*(L^2+Gm)
  have hA:0≤A:=by unfold A; positivity
  have hNd:=actual_london_nearest_distance y hOther hR hSep
  have hMarg:=fun i:S=>actual_london_correlated_signed_marginal μ φ hφ hNorm he (ψ (g i)) (hψ (g i)) (hL (g i)) (hRt (g i))
    (a (g i)) (b (g i)) (hpair (g i)) (hUnique (g i)) r i
  have hMom:∀i:S,Integrable (fun x:E=>‖x‖^2*|τ i x|) μ∧(∫x:E,‖x‖^2*|τ i x| ∂μ)≤A*londonInternalPairRow y g i:=by
    intro i
    have H:=actual_london_correlated_marginal_second_moment μ φ hφ hNorm he hGm hφMom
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
  exact actual_london_physical_signed_cross_group_energy μ hDim y g hR hOther hSep τ
    (fun i=>(hMarg i).1) (fun i=>(hMarg i).2.2.1) (fun i=>(hMarg i).2.1) hSupp hA hMom

#print axioms actual_london_physical_signed_cross_group_energy
#print axioms actual_london_correlated_groups_cross_energy
end
end LondonLower
