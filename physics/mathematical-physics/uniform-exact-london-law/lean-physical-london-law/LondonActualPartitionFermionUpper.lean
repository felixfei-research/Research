import LondonActualPartitionNeutralSplit
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G] {I:Type*} [Fintype I]

/-- Global physical spin-position product upper estimate on
arbitrarily many disjoint groups of arbitrary, unequal sizes.
All group measures, wave normalizations, slopes, genuine nuclear
form, complex fermionic Sobolev domain, and actual within/cross
energy decomposition have been proved, so this last inequality
uses only the numerical local energy estimates and the estimate
of the actual full product cross energy. -/
theorem actual_london_partition_fermionic_upper
    (g:S→G)(b:I→E)(y:S→E)(s:S→ℝ)(hs:∀i,0<s i)
    (hDist:∀(i j:S),i≠j→(s i≤‖y j-y i‖))
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hF:∀k,londonGroupFormAdmissible μ b (W k))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1)
    (hD:∀k,∀ᵐx:LondonGroupSites g k→E ∂Measure.pi (fun _:LondonGroupSites g k=>μ),∀i j,
      DifferentiableAt ℝ (fun t:ℝ=>W k (londonSiteLine x i (b j) t)) 0)
    (hBL:∀k,londonBoundedLip (W k))
    (hSupp:∀k x i,s i.1/10≤‖x i‖→W k x=0)
    (ζ:(S→Fin 2)→ℂ)(hζ:(∑t:S→Fin 2,‖ζ t‖^2)=1)
    (localUpper:G→ℝ)(hLocal:∀k,
      londonOneBodyForm μ b (W k)+
      (∫x:LondonGroupSites g k→E,(W k x)^2*londonFullNeutralPotential (londonGroupRestriction g y k) x
       ∂Measure.pi (fun _:LondonGroupSites g k=>μ))≤localUpper k)
    (crossUpper:ℝ)(hCross:
      (∫x:S→E,(londonPartitionProduct g W x)^2*londonCrossNeutralPotential g y x
        ∂Measure.pi (fun _:S=>μ))≤crossUpper):
    let P:=londonPartitionProduct g W
    (∑t:S→Fin 2,∫x:S→E,‖londonFermionTrial y P ζ x t‖^2 ∂Measure.pi (fun _:S=>μ))=1 ∧
    (∀t:S→Fin 2,londonGroupWeakH1 μ b (fun x:S→E=>(londonFermionTrial y P ζ x t).re) ∧
       londonGroupWeakH1 μ b (fun x:S→E=>(londonFermionTrial y P ζ x t).im)) ∧
    londonFermionPhysicalForm μ b y P ζ+(Fintype.card S:ℝ)/2≤(∑k:G,localUpper k)+crossUpper:=by
  intro P
  obtain ⟨hAdm,hPL,hPD,hPN,hOB⟩:=actual_london_partition_group_spatial_form μ g b W hF hN hD hBL
  have hPS:∀x i,s i/10≤‖x i‖→P x=0:=by
    intro x i hi
    unfold P londonPartitionProduct
    exact Finset.prod_eq_zero (Finset.mem_univ (g i)) (hSupp (g i) (londonGroupRestriction g x (g i)) ⟨i,rfl⟩ hi)
  have hsep:∀(i j:S),i≠j→(s i/10+s j/10≤‖y i-y j‖):=by
    intro i j hn
    have h1:s i≤‖y i-y j‖:=by simpa [norm_sub_rev] using hDist i j hn
    have h2:=hDist j i hn.symm
    linarith [hs i]
  have hn:=(actual_london_fermion_norm_isometry μ y (fun i=>s i/10) hsep P hPS hAdm.1 ζ).2
  rw [hζ,hPN,mul_one] at hn
  refine ⟨hn,?_,?_⟩
  · intro t
    obtain ⟨h1,h2,_,_⟩:=actual_london_fermion_complex_weak_H1 μ b y (fun i=>s i/10) P hPL hPS hAdm.1 hPD hAdm.2.1 ζ t
    exact ⟨h1,h2⟩
  · have hPhys:=actual_london_fermion_full_physical_form μ b y s hs hDist P hAdm hPS hPD ζ
    rw [hζ,hPN,one_mul,mul_one,hOB] at hPhys
    have hNeutral:=(actual_london_partition_neutral_energy_split μ g b y s hs hDist W hF hN hSupp).2
    rw [hNeutral,←add_assoc,←Finset.sum_add_distrib] at hPhys
    have H:=(Finset.sum_le_sum (s:=Finset.univ) (fun k _=>hLocal k)).trans (le_rfl)
    linarith

#print axioms actual_london_partition_fermionic_upper
end
end LondonLower
