import LondonActualFiberMarginal
import LondonActualCrossMomentThreshold
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G]
variable {T:G→Type*} [∀k,Fintype (T k)] [∀k,DecidableEq (T k)]

/-- The original quantitative R21 cross-group estimate is now
an estimate of the actual full correlated group product energy,
not merely an isolated product-of-marginals expression.
The physical one-site signed marginal is proved identical after
restricting to its group fiber; actual normalized group wave
marginals yield the exact two-group observable readout. -/
theorem actual_london_partition_quantitative_cross_at_cutoff
    (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)
    (R0:ℝ)(hR0:0<R0)(hMoment:∀s:ℝ,R0≤s→
      Integrable (fun x:E=>‖x‖^2*(londonGroundCutOrbital μ χ s x)^2) μ ∧
      (∫x:E,‖x‖^2*(londonGroundCutOrbital μ χ s x)^2 ∂μ)≤6):
    ∀(y:S→E)(g:S→G)(R:ℝ),R0≤R→
    (∀i:S,∃j:S,j≠i)→(∀(i j:S),i≠j→R≤dist (y i) (y j))→
    ∀(ψ:(k:G)→T k→E→E→ℝ),
    (∀k p,MemLp (fun z:E×E=>ψ k p z.1 z.2) 2 (μ.prod μ))→
    (∀k p x z,ψ k p (-x) z= -ψ k p x z)→(∀k p x z,ψ k p x (-z)= -ψ k p x z)→
    ∀(L K:ℝ),0≤L→0≤K→L≤R/10→
    (∀k p x z,L≤‖x‖→ψ k p x z=0)→(∀k p x z,L≤‖z‖→ψ k p x z=0)→
    (∀k p,(∫z:E×E,(ψ k p z.1 z.2)^2 ∂μ.prod μ)≤K)→
    ∀(a b:(k:G)→T k→LondonGroupSites g k),
    (∀k p,a k p≠b k p)→
    (∀k p q,p≠q→({a k p,b k p}:Finset (LondonGroupSites g k))≠{a k q,b k q})→
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (londonNearestDist y i)
    let r:=fun i j:S=>dist (y i) (y j)
    let W:=fun k:G=>londonCorrelatedGroupTrial μ (fun i:LondonGroupSites g k=>φ i.1) (ψ k) (a k) (b k)
      (fun i j:LondonGroupSites g k=>r i.1 j.1)
    let P:=londonPartitionProduct g W
    let A:=K*(L^2+6)
    |(∫x:S→E,(P x)^2*londonCrossNeutralPotential g y x ∂Measure.pi (fun _:S=>μ))|≤
      (6528:ℝ)*A^2*6291456*(R^11)⁻¹*londonWeight r:=by
  have hBound:=actual_london_correlated_full_neutral_cross_energy_at_cutoff (G:=G) (T:=T) (S:=S)
    μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out R0 hR0 hMoment
  intro y g R hRle hOther hSep ψ hψ hL hRt L K hLp hK hLsmall hSuppL hSuppR hψMom a b hpair hUnique φ r W P A
  let a':=(fun (k:G)(p:T k)=>(a k p).1)
  let b':=(fun (k:G)(p:T k)=>(b k p).1)
  let s:=londonNearestDist y
  let τ:=fun i:S=>londonCorrelatedSignedMarginal μ φ (ψ (g i)) (a' (g i)) (b' (g i)) r i
  let d:=fun i x=>(φ i x)^2+τ i x
  have hR:0<R:=hR0.trans_le hRle
  have hNd:=actual_london_nearest_distance y hOther hR hSep
  have hs:∀i,0<s i:=fun i=>hR.trans_le (hNd i).1
  have hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖):=by
    intro i j hn
    have H: s i≤dist (y i) (y j):=(hNd i).2.1 j hn.symm
    simpa [dist_eq_norm,norm_sub_rev] using H
  have hCut:=fun i:S=>actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)
  have hφcont:∀i,Continuous (φ i):=by
    intro i;unfold φ londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw;fun_prop
  have hφ:∀i,MemLp (φ i) 2 μ:=fun i=>(memLp_two_iff_integrable_sq (hφcont i).aestronglyMeasurable).2 (hCut i).2.1.1
  have hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1:=fun i=>(hCut i).2.1.2
  have he:∀i x,φ i (-x)=φ i x:=fun i x=>(hCut i).2.2.1 _ _ (norm_neg _)
  have hφSupp:∀i x,s i/10≤‖x‖→φ i x=0:=fun i=>(hCut i).2.2.2
  have hLsmall':∀i,L≤s i/10:=fun i=>by linarith [hLsmall,(hNd i).1]
  have hpair':∀k p,a' k p≠b' k p:=fun k p H=>hpair k p (Subtype.ext H)
  have hUnique':∀k p q,p≠q→({a' k p,b' k p}:Finset S)≠{a' k q,b' k q}:=
    fun k=>london_lifted_pair_unique g k (a k) (b k) (hUnique k)
  have hGroup:∀k p,g (a' k p)=k∧g (b' k p)=k:=fun k p=>⟨(a k p).2,(b k p).2⟩
  have hR21:=hBound y g R hRle hOther hSep ψ hψ hL hRt L K hLp hK hLsmall hSuppL hSuppR hψMom
    a' b' hpair' hUnique' hGroup
  have hWg:=fun k:G=>actual_london_normalized_correlated_group_trial μ (fun i:LondonGroupSites g k=>φ i.1)
    (fun i=>hφ i.1) (fun i=>hNorm i.1) (fun i=>he i.1) (ψ k) (hψ k) (hL k) (hRt k)
    (a k) (b k) (hpair k) (hUnique k) (fun i j:LondonGroupSites g k=>r i.1 j.1)
  have hW:∀k,MemLp (W k) 2 (Measure.pi (fun _:LondonGroupSites g k=>μ)):=fun k=>(hWg k).1
  have hWN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1:=fun k=>(hWg k).2.2.2
  have hWS:∀k x i,s i.1/10≤‖x i‖→W k x=0:=by
    intro k x i hi
    unfold W londonCorrelatedGroupTrial londonPairExcitation
    rw [london_ground_product_outside_zero _ (fun j:LondonGroupSites g k=>s j.1) (fun j=>hφSupp j.1) x i hi]
    have hZero:∀p:T k,londonPairOrbitalProduct (fun i:LondonGroupSites g k=>φ i.1) (ψ k p) (a k p) (b k p) x=0:=
      fun p=>london_pair_product_outside_zero _ (fun j:LondonGroupSites g k=>s j.1) (fun j=>hφSupp j.1) (ψ k p) (a k p) (b k p)
        L (fun j=>hLsmall' j.1) (hSuppL k p) (hSuppR k p) x i hi
    simp [hZero]
  have hMarg:=fun i:S=>actual_london_correlated_signed_marginal μ φ hφ hNorm he (ψ (g i)) (hψ (g i)) (hL (g i)) (hRt (g i))
    (a' (g i)) (b' (g i)) (hpair' (g i)) (hUnique' (g i)) r i
  have hdI:∀i,Integrable (d i) μ:=fun i=>(hφ i).integrable_sq.add (hMarg i).1
  have hdS:∀i x,s i/10≤‖x‖→d i x=0:=by
    intro i x hx
    have H:=actual_london_correlated_signed_marginal_support μ φ (ψ (g i)) (a' (g i)) (b' (g i)) r i
      (L:=s i/10) (hφSupp i) (fun p u v hu=>hSuppL _ p _ _ ((hLsmall' i).trans hu)) (fun p u v hv=>hSuppR _ p _ _ ((hLsmall' i).trans hv)) x hx
    simp [d,τ,hφSupp i x hx,H]
  have hRead:∀(i:S)(F:E→ℝ),Measurable F→∀C:ℝ,0≤C→(∀x,|F x|≤C)→
      (∫x:LondonGroupSites g (g i)→E,F (x ⟨i,rfl⟩)*(W (g i) x)^2 ∂Measure.pi (fun _:LondonGroupSites g (g i)=>μ))=
        ∫z:E,F z*d i z ∂μ:=by
    intro i F hF C hC hFB
    let k:=g i
    let i':LondonGroupSites g k:=⟨i,rfl⟩
    let τlocal:=londonCorrelatedSignedMarginal μ (fun i:LondonGroupSites g k=>φ i.1) (ψ k) (a k) (b k)
      (fun i j:LondonGroupSites g k=>r i.1 j.1) i'
    have H:=actual_london_correlated_signed_marginal μ (fun i:LondonGroupSites g k=>φ i.1)
      (fun i=>hφ i.1) (fun i=>hNorm i.1) (fun i=>he i.1) (ψ k) (hψ k) (hL k) (hRt k)
      (a k) (b k) (hpair k) (hUnique k) (fun i j:LondonGroupSites g k=>r i.1 j.1) i'
    have hRead0:=H.2.2.2 F hF hC hFB
    have hτ:τlocal=τ i:=actual_london_fiber_marginal_eq μ g k φ (ψ k) (a k) (b k) r i'
    change (∫x:LondonGroupSites g (g i)→E,F (x ⟨i,rfl⟩)*(W (g i) x)^2 ∂Measure.pi (fun _:LondonGroupSites g (g i)=>μ))-
      (∫z:E,F z*(φ i z)^2 ∂μ)=∫z:E,F z*τlocal z ∂μ at hRead0
    rw [hτ] at hRead0
    have h1:=((hφ i).integrable_sq).bdd_mul hF.aestronglyMeasurable ⟨C,fun z=>by simpa [Real.norm_eq_abs] using hFB z⟩
    have h2:Integrable (fun z:E=>F z*τ i z) μ:=(hMarg i).1.bdd_mul hF.aestronglyMeasurable ⟨C,fun z=>by simpa [Real.norm_eq_abs] using hFB z⟩
    unfold d
    simp_rw [mul_add]
    rw [integral_add h1 h2]
    linarith
  have hCross:=actual_london_partition_cross_full_readout μ g y s hs hDist W hW hWN hWS d hdI hdS hRead
  rw [hCross]
  exact hR21.2

#print axioms actual_london_partition_quantitative_cross_at_cutoff
end
end LondonLower
