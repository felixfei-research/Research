import LondonActualTwoMarginalReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G]

/-- Exact cross-pair expectation of the actual full correlated
group product equals the product of the genuine one-site
marginal densities. The locally bounded Coulomb neutral
potential is replaced by a globally bounded clipping only
where necessary, and the equality with the original potential
is reclaimed on both physical and marginal supports. -/
theorem actual_london_partition_cross_pair_readout
    (g:S→G)(y:S→E)(s:S→ℝ)(hs:∀i,0<s i)
    (hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖))
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hW:∀k,MemLp (W k) 2 (Measure.pi (fun _:LondonGroupSites g k=>μ)))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1)
    (hSupp:∀k x i,s i.1/10≤‖x i‖→W k x=0)
    (d:S→E→ℝ)(hdI:∀i,Integrable (d i) μ)(hdS:∀i x,s i/10≤‖x‖→d i x=0)
    (hRead:∀(i:S)(T:E→ℝ),Measurable T→∀C:ℝ,0≤C→(∀x,|T x|≤C)→
      (∫x:LondonGroupSites g (g i)→E,T (x ⟨i,rfl⟩)*(W (g i) x)^2 ∂Measure.pi (fun _:LondonGroupSites g (g i)=>μ))=
        ∫z:E,T z*d i z ∂μ)
    (i j:S)(hij:g i≠g j):
    let P:=londonPartitionProduct g W
    let V:=londonNeutralPairPotential (y j-y i)
    Integrable (fun x:S→E=>(P x)^2*V (x i) (x j)) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,(P x)^2*V (x i) (x j) ∂Measure.pi (fun _:S=>μ))=
       ∫p:E×E,d i p.1*d j p.2*V p.1 p.2 ∂μ.prod μ:=by
  intro P V
  let ν:=Measure.pi (fun _:S=>μ)
  let R:=londonGroupRestriction (E:=E) g
  let D:=fun k:G=>LondonGroupSites g k
  let μk:=fun k:G=>Measure.pi (fun _:D k=>μ)
  let a:=y j-y i
  let C:ℝ:=8*‖a‖⁻¹
  let K:=fun p:E×E=>max (-C) (min C (V p.1 p.2))
  have hne:i≠j:=fun H=>hij (congrArg g H)
  have h1:s i≤‖a‖:=hDist i j hne
  have h2:s j≤‖a‖:=by simpa [a,norm_sub_rev] using hDist j i hne.symm
  have ha:0<‖a‖:=(hs i).trans_le h1
  have hC:0≤C:=by unfold C;positivity
  have hK:Measurable K:=by unfold K V londonNeutralPairPotential;measurability
  have hKb:∀p:E×E,|K p|≤C:=by
    intro p;rw [abs_le];constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hKeq:∀u v:E,‖u‖<s i/10→‖v‖<s j/10→K (u,v)=V u v:=by
    intro u v hu hv
    have H:|V u v|≤C:=london_neutral_pair_uniform_kernel_bound a u v ha
      (by linarith) (by linarith)
    unfold K
    rw [min_eq_right (abs_le.mp H).2,max_eq_right (abs_le.mp H).1]
  have hPL:MemLp P 2 ν:=london_partition_product_memLp μ g W hW
  have hPS:∀x k,s k/10≤‖x k‖→P x=0:=by
    intro x k hk
    unfold P londonPartitionProduct
    exact Finset.prod_eq_zero (Finset.mem_univ (g k)) (hSupp (g k) (R x (g k)) ⟨k,rfl⟩ hk)
  have hI:Integrable (fun x:S→E=>(P x)^2*V (x i) (x j)) ν:=by
    simpa [pow_two] using (london_supported_neutral_cross_integrable μ P P hPL hPL s hPS a ha i j h1 h2).1
  let T:=fun p:(D (g i)→E)×(D (g j)→E)=>
    K (p.1 ⟨i,rfl⟩,p.2 ⟨j,rfl⟩)*((W (g i) p.1)^2*(W (g j) p.2)^2)
  have H:=actual_london_two_marginal_readout μ (μk (g i)) (μk (g j))
     (fun x:D (g i)→E=>x ⟨i,rfl⟩) (fun x:D (g j)→E=>x ⟨j,rfl⟩)
     (measurable_pi_apply _) (measurable_pi_apply _)
     (fun x=>(W (g i) x)^2) (fun x=>(W (g j) x)^2) (d i) (d j)
     (hW (g i)).integrable_sq (hW (g j)).integrable_sq (hdI i) (hdI j) (hRead i) (hRead j) K hK hC hKb
  have hFactor:=actual_london_partition_two_group_factor μ g W hW hN (g i) (g j) hij T H.1
  have hEq:(fun x:S→E=>(P x)^2*V (x i) (x j))=
      (fun x:S→E=>T (R x (g i),R x (g j))*(∏k∈(Finset.univ.erase (g i)).erase (g j),(W k (R x k))^2)):=by
    funext x
    have hP2:P x^2=(W (g i) (R x (g i)))^2*(W (g j) (R x (g j)))^2*
        ∏k∈(Finset.univ.erase (g i)).erase (g j),(W k (R x k))^2:=by
      unfold P londonPartitionProduct R
      rw [←Finset.prod_pow,←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (g i)),←Finset.mul_prod_erase _ _ (show g j∈Finset.univ.erase (g i) from by simp [hij.symm])]
      ring
    unfold T
    change _=K (x i,x j)*((W (g i) (R x (g i)))^2*(W (g j) (R x (g j)))^2)*_
    rw [hP2]
    by_cases hi:‖x i‖<s i/10
    · by_cases hj:‖x j‖<s j/10
      · rw [hKeq _ _ hi hj];ring
      · have hZ:W (g j) (R x (g j))=0:=hSupp (g j) _ ⟨j,rfl⟩ (le_of_not_gt hj)
        simp [hZ]
    · have hZ:W (g i) (R x (g i))=0:=hSupp (g i) _ ⟨i,rfl⟩ (le_of_not_gt hi)
      simp [hZ]
  refine ⟨hI,?_⟩
  rw [hEq,hFactor.2,H.2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change K (p.1,p.2)*(d i p.1*d j p.2)=d i p.1*d j p.2*V p.1 p.2
  by_cases hi:‖p.1‖<s i/10
  · by_cases hj:‖p.2‖<s j/10
    · rw [hKeq _ _ hi hj];ring
    · simp [hdS j p.2 (le_of_not_gt hj)]
  · simp [hdS i p.1 (le_of_not_gt hi)]

/-- The entire actual cross product potential energy is exactly
the sum of pairwise physical marginal integrals. This is the
missing R21-to-R30 bridge, at the abstract but literal marginal
readout level. -/
theorem actual_london_partition_cross_full_readout
    (g:S→G)(y:S→E)(s:S→ℝ)(hs:∀i,0<s i)
    (hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖))
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hW:∀k,MemLp (W k) 2 (Measure.pi (fun _:LondonGroupSites g k=>μ)))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1)
    (hSupp:∀k x i,s i.1/10≤‖x i‖→W k x=0)
    (d:S→E→ℝ)(hdI:∀i,Integrable (d i) μ)(hdS:∀i x,s i/10≤‖x‖→d i x=0)
    (hRead:∀(i:S)(T:E→ℝ),Measurable T→∀C:ℝ,0≤C→(∀x,|T x|≤C)→
      (∫x:LondonGroupSites g (g i)→E,T (x ⟨i,rfl⟩)*(W (g i) x)^2 ∂Measure.pi (fun _:LondonGroupSites g (g i)=>μ))=
        ∫z:E,T z*d i z ∂μ):
    (∫x:S→E,(londonPartitionProduct g W x)^2*londonCrossNeutralPotential g y x ∂Measure.pi (fun _:S=>μ))=
      (1/2:ℝ)*(∑i:S,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
      ∫p:E×E,d i p.1*d j p.2*londonNeutralPairPotential (y j-y i) p.1 p.2 ∂μ.prod μ):=by
  let P:=londonPartitionProduct g W
  let ν:=Measure.pi (fun _:S=>μ)
  have H:=fun i j hij=>actual_london_partition_cross_pair_readout μ g y s hs hDist W hW hN hSupp d hdI hdS hRead i j hij
  have hEq:(fun x:S→E=>P x^2*londonCrossNeutralPotential g y x)=
     (fun x:S→E=>(1/2:ℝ)*(∑i:S,∑j∈(Finset.univ.erase i).filter (fun j=>g i≠g j),
       (P x)^2*londonNeutralPairPotential (y j-y i) (x i) (x j))):=by
    funext x
    unfold londonCrossNeutralPotential
    simp_rw [←Finset.mul_sum]
    ring
  change (∫x:S→E,P x^2*londonCrossNeutralPotential g y x ∂ν)=_
  rw [hEq,integral_const_mul,integral_finset_sum Finset.univ]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j hj=>(H i j (Finset.mem_filter.mp hj).2).1)]
    apply Finset.sum_congr rfl
    intro j hj
    exact (H i j (Finset.mem_filter.mp hj).2).2
  · intro i _
    exact integrable_finset_sum _ (fun j hj=>(H i j (Finset.mem_filter.mp hj).2).1)

#print axioms actual_london_partition_cross_pair_readout
#print axioms actual_london_partition_cross_full_readout
end
end LondonLower
