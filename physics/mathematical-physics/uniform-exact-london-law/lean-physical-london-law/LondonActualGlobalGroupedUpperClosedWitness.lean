import LondonActualGlobalWeakTrialData
import LondonActualPartitionWeights
import LondonActualPartitionCrossMomentThreshold
import LondonActualAtomicBudgetUniform
universe u v
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 13000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Full quantitative physical grouped upper estimate, conditioned
only on actual compact odd/odd near-optimal C6 pair waves and a
bounded partition. The actual shifted atomic tail, every local
correlated energy, full real-group product kinetic+Coulomb form,
true quantitative cross energy, fermionic antisymmetrization and
complex H¹ are linked in this one kernel-verified endpoint. -/
theorem actual_london_quantitative_grouped_upper_closed_witness
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)(hχ'in:∀t≤(1/20:ℝ),χ' t=0)
    {J:ℝ}(hJ:0≤J)(hJd:∀t,|χ' t|≤J)
    {δ εa:ℝ}(hδ:0<δ)(hεa:0<εa):
    ∃R0:ℝ,0<R0 ∧
    ∀(S:Type u) [Fintype S] [LinearOrder S],∀(G:Type v) [Fintype G] [DecidableEq G],
    ∀(y:S→E)(g:S→G)(R:ℝ),R0≤R→
    (∀i:S,∃j:S,j≠i)→(∀(i j:S),i≠j→R≤dist (y i) (y j))→
    ∀(ψ:(k:G)→LondonOrderedPair (LondonGroupSites g k)→E→E→ℝ),
    (∀k p,ContDiff ℝ 1 (fun z:E×E=>ψ k p z.1 z.2))→
    (∀k p x z,ψ k p (-x) z= -ψ k p x z)→(∀k p x z,ψ k p x (-z)= -ψ k p x z)→
    ∀(L K M C6 ε:ℝ),0≤L→0≤K→0≤M→0≤C6→0≤ε→L≤R/20→
    (∀k p x z,L≤‖x‖→ψ k p x z=0)→(∀k p x z,L≤‖z‖→ψ k p x z=0)→
    (∀k p,(∫z:E×E,(ψ k p z.1 z.2)^2 ∂μ.prod μ)≤K)→
    (∀k:G,(Fintype.card (LondonOrderedPair (LondonGroupSites g k)):ℝ)≤M)→
    (∀(k:G)(p:LondonOrderedPair (LondonGroupSites g k)),C6-ε≤
      2*(∫z:E×E,londonC6Source μ
        (‖y (londonPairSecond p).1-y (londonPairFirst p).1‖⁻¹ •
          (y (londonPairSecond p).1-y (londonPairFirst p).1)) z*ψ k p z.1 z.2 ∂μ.prod μ)-
        londonPairAtomicForm μ b (ψ k p))→
    ∀ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1→
    let s:=londonNearestDist y
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (s i)
    let r:=fun i j:S=>dist (y i) (y j)
    let W:=fun k:G=>londonCorrelatedGroupTrial μ (fun i:LondonGroupSites g k=>φ i.1) (ψ k) londonPairFirst londonPairSecond
      (fun i j:LondonGroupSites g k=>r i.1 j.1)
    let P:=londonPartitionProduct g W
    let A:=K*(L^2+6)
    let CErr:=6144*L^3*R⁻¹*((K+1)/2)+64*δ*L^2*((K+1)/2)+8*M*R⁻¹*K+C6*K*M*(R^6)⁻¹
    (∑t:S→Fin 2,∫x:S→E,‖londonFermionTrial y P ζ x t‖^2 ∂Measure.pi (fun _:S=>μ))=1 ∧
    (∃U:LondonPhysicalWeakSpinData (S:=S) μ b,U.wave=londonFermionTrial y P ζ ∧
       londonWeakFermionic μ U.wave ∧ londonWeakSpinfulEnergy μ b y U=londonFermionPhysicalForm μ b y P ζ) ∧
    londonFermionPhysicalForm μ b y P ζ+(Fintype.card S:ℝ)/2≤
      εa*londonWeight r-(C6-ε-CErr)*londonPartitionPairWeight g y+
      (6528:ℝ)*A^2*6291456*(R^11)⁻¹*londonWeight r:=by
  -- The physical moment threshold is chosen before any partition.
  obtain ⟨R0c,hR0c,hMoment⟩:=actual_london_cutoff_physical_second_moment μ hDim χ hχ hχ0 hχ1 hχin hχout
  obtain ⟨R0a,hR0a,hAtom⟩:=actual_london_all_site_cutoff_energy_budget_uniform μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout
    hχ'out hχ'in hJ hJd hεa
  let d0:=min δ (1/2:ℝ)
  have hd0:0<d0:=lt_min hδ (by norm_num)
  obtain ⟨Rt,hTail0⟩:=eventually_atTop.1 (actual_london_hydrogen_cutoff_tail_decay.eventually (gt_mem_nhds hd0))
  let R0:=max 1 (max Rt (max R0c R0a))
  have hR0:0<R0:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R0,hR0,?_⟩
  intro S _ _ G _ _ y g R hRle hOther hSep ψ hψ hL hRt L K M C6 ε hLp hK hM hC hε hLsmall hSuppL hSuppR hNormψ hCard hNear ζ hζ s φ r W P A CErr
  have hR:0<R:=hR0.trans_le hRle
  have hNd:=actual_london_nearest_distance y hOther hR hSep
  have hs:∀i,0<s i:=fun i=>hR.trans_le (hNd i).1
  have hsR:∀i,R≤s i:=fun i=>(hNd i).1
  have hLs:∀i,L≤s i/20:=fun i=>by linarith [hLsmall,hsR i]
  have hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖):=by
    intro i j hn
    simpa [dist_eq_norm,norm_sub_rev] using (hNd i).2.1 j hn.symm
  have hTail:∀i,londonGroundTail (s i)≤δ:=by
    intro i
    have h1:1≤s i:=(le_max_left _ _).trans (hRle.trans (hsR i))
    have hRt:Rt≤s i:=(le_max_left _ _).trans ((le_max_right _ _).trans (hRle.trans (hsR i)))
    have H:=hTail0 (s i) hRt
    change (s i)^6*londonGroundTail (s i)<d0 at H
    have hPow:1≤(s i)^6:=one_le_pow₀ h1
    have hTailN:0≤londonGroundTail (s i):=by unfold londonGroundTail; positivity
    have HH:=mul_le_mul_of_nonneg_right hPow hTailN
    linarith [min_le_left δ (1/2:ℝ)]
  have hBeta:∀i,1/2≤londonGroundCutMass μ χ (s i):=by
    intro i
    have h1:1≤s i:=(le_max_left _ _).trans (hRle.trans (hsR i))
    have hRt:Rt≤s i:=(le_max_left _ _).trans ((le_max_right _ _).trans (hRle.trans (hsR i)))
    have H:=hTail0 (s i) hRt
    change (s i)^6*londonGroundTail (s i)<d0 at H
    have hPow:1≤(s i)^6:=one_le_pow₀ h1
    have hTailN:0≤londonGroundTail (s i):=by unfold londonGroundTail; positivity
    have HH:=mul_le_mul_of_nonneg_right hPow hTailN
    have hT:= (actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)).1.2.2
    linarith [min_le_right δ (1/2:ℝ)]
  let D:=fun k:G=>LondonGroupSites g k
  let yk:=fun k:G=>fun i:D k=>y i.1
  let sk:=fun k:G=>fun i:D k=>s i.1
  let rnorm:=fun k:G=>fun i j:D k=>‖yk k j-yk k i‖
  have hr:∀(k:G)(i j:D k),r i.1 j.1=rnorm k i j:=by
    intro k i j;unfold r rnorm yk;rw [dist_eq_norm,norm_sub_rev]
  have hWnorm:∀k,W k=londonCorrelatedGroupTrial μ (fun i:D k=>φ i.1) (ψ k) londonPairFirst londonPairSecond (rnorm k):=by
    intro k;unfold W;congr 1;funext i j;exact hr k i j
  have hPgate:=fun k:G=>actual_london_correlated_spatial_gate μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out
    hJ hJd (sk k) (fun i=>hs _) (ψ k) (hψ k) (hL k) (hRt k) L hLp (fun i=>by linarith [hLs i.1,hs i.1])
    (hSuppL k) (hSuppR k) londonPairFirst londonPairSecond london_pair_index_ne london_pair_index_unique (rnorm k)
  have hF:∀k,londonGroupFormAdmissible μ b (W k):=by intro k;rw [hWnorm];exact (hPgate k).1
  have hBL:∀k,londonBoundedLip (W k):=by intro k;rw [hWnorm];exact (hPgate k).2.1
  have hSupp:∀k x i,s i.1/10≤‖x i‖→W k x=0:=by intro k;rw [hWnorm];exact (hPgate k).2.2.1
  have hWD:∀k,∀ᵐx:D k→E ∂Measure.pi (fun _:D k=>μ),∀i j,DifferentiableAt ℝ (fun t:ℝ=>W k (londonSiteLine x i (b j) t)) 0:=by
    intro k;rw [hWnorm];exact (hPgate k).2.2.2.1
  have hWN:∀k,(∫x:D k→E,(W k x)^2 ∂Measure.pi (fun _:D k=>μ))=1:=by intro k;rw [hWnorm];exact (hPgate k).2.2.2.2
  let loc:=fun k:G=>(∑i:D k,londonHydrogenShiftedForm μ (φ i.1))-(C6-ε-CErr)*londonLocalPairWeight g y k
  have hLoc:∀k,londonOneBodyForm μ b (W k)+(∫x:D k→E,(W k x)^2*londonFullNeutralPotential (yk k) x ∂Measure.pi (fun _:D k=>μ))≤loc k:=by
    intro k
    have H:=actual_london_within_group_upper μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hχ'in
      hJ hJd (sk k) (fun i=>hs _) (yk k) (ψ k) (hψ k) (hL k) (hRt k) hLp hK (fun i=>hLs i.1) (hSuppL k) (hSuppR k) (hNormψ k)
      londonPairFirst londonPairSecond london_pair_index_ne london_pair_index_unique hR hM hδ.le hC hε
      (fun p=>by change R≤rnorm k _ _;rw [←hr k];exact hSep _ _ (fun H=>london_pair_index_ne p (Subtype.ext H)))
      (fun p=>hDist _ _ (fun H=>london_pair_index_ne p (Subtype.ext H)))
      (fun p=>by rw [norm_sub_rev];exact hDist _ _ (fun H=>london_pair_index_ne p (Subtype.ext H.symm)))
      (hCard k) (fun i=>hBeta i.1) (fun i=>hTail i.1) (hNear k)
    have H2:=(show ∀p:LondonOrderedPair (D k),‖yk k (londonPairSecond p)-yk k (londonPairFirst p)‖=
      r (londonPairFirst p).1 (londonPairSecond p).1 from fun p=>(hr k _ _).symm)
    -- Exact identification of the true local neutral potential and weight.
    dsimp only at H
    have hWeight:(∑p:LondonOrderedPair (D k),(‖yk k (londonPairSecond p)-yk k (londonPairFirst p)‖^6)⁻¹)=londonLocalPairWeight g y k:=by
      simp_rw [H2]
      rfl
    rw [hWeight] at H
    change londonOneBodyForm μ b (londonCorrelatedGroupTrial μ (fun i:D k=>φ i.1) (ψ k) londonPairFirst londonPairSecond (rnorm k))+
      (∫x:D k→E,(londonCorrelatedGroupTrial μ (fun i:D k=>φ i.1) (ψ k) londonPairFirst londonPairSecond (rnorm k) x)^2*
        londonGroupNeutralPotential (yk k) londonPairFirst londonPairSecond x ∂Measure.pi (fun _:D k=>μ))-
      (∑i:D k,londonHydrogenShiftedForm μ (φ i.1))≤ -(C6-ε-CErr)*londonLocalPairWeight g y k at H
    rw [←hWnorm k] at H
    simp_rw [london_full_neutral_ordered_pairs]
    unfold loc
    linarith only [H]
  have hRc: R0c≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRle))
  have hRa: R0a≤R:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRle))
  have hCross:=actual_london_partition_quantitative_cross_at_cutoff (S:=S) (G:=G)
    (T:=fun k=>LondonOrderedPair (D k)) μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out R0c hR0c hMoment
    y g R hRc hOther hSep ψ (fun k p=>(actual_london_smooth_compact_pair_form_domain μ hDim (ψ k p) (hψ k p) hLp (hSuppL k p) (hSuppR k p) b).1)
    hL hRt L K hLp hK (by linarith) hSuppL hSuppR hNormψ (fun _=>londonPairFirst) (fun _=>londonPairSecond)
    (fun _=>london_pair_index_ne) (fun _=>london_pair_index_unique)
  let X:= (6528:ℝ)*A^2*6291456*(R^11)⁻¹*londonWeight r
  have hCross1:(∫x:S→E,(P x)^2*londonCrossNeutralPotential g y x ∂Measure.pi (fun _:S=>μ))≤X:=
    (le_abs_self _).trans hCross
  obtain ⟨hNorm,hH1,hEnergy⟩:=actual_london_partition_fermionic_upper μ g b y s hs hDist W hF hWN hWD hBL hSupp ζ hζ loc
    hLoc X hCross1
  obtain ⟨hAdm,hPL,hPD,hPN,hOB⟩:=actual_london_partition_group_spatial_form μ g b W hF hWN hWD hBL
  have hPS:∀x i,s i/10≤‖x i‖→P x=0:=by
    intro x i hi
    unfold P londonPartitionProduct
    exact Finset.prod_eq_zero (Finset.mem_univ (g i)) (hSupp (g i) (londonGroupRestriction g x (g i)) ⟨i,rfl⟩ hi)
  have hClosed:=actual_london_fermion_trial_closed_data μ b y (fun i=>s i/10) P hPL hPS hAdm.1 hPD hAdm.2.1 ζ
  have hAtom1: (∑i:S,londonHydrogenShiftedForm μ (φ i))≤εa*londonWeight r:=(hAtom S y hOther (fun i j hn=>hRa.trans (hSep i j hn))).2
  have hSumLoc:(∑k:G,loc k)=(∑i:S,londonHydrogenShiftedForm μ (φ i))-(C6-ε-CErr)*londonPartitionPairWeight g y:=by
    unfold loc londonPartitionPairWeight
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    exact london_partition_sum_site g (fun i=>londonHydrogenShiftedForm μ (φ i))
  rw [hSumLoc] at hEnergy
  exact ⟨hNorm,hClosed,by unfold X at hEnergy;linarith only [hEnergy,hAtom1]⟩

#print axioms actual_london_quantitative_grouped_upper_closed_witness
end
end LondonLower
