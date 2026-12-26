import LondonActualIonicSpectatorPauli
import LondonActualPairSpectatorCoreGap
import LondonActualNonsharpIonicChemical
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonAssignedIonicOneBody (b:I→E)(F:((S⊕T)→E)→ℝ):ℝ:=
  ∑i:S,∫q:(S⊕T)→E,londonOneBodySiteDensity b F q (Sum.inl i) ∂londonManyMeasure μ (S⊕T)

def londonAssignedIonicHalfRepulsion (F:((S⊕T)→E)→ℝ):ℝ:=
  (1/4:ℝ)*(∑i:S,∑j:S,∫q:(S⊕T)→E,‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹*(F q)^2 ∂londonManyMeasure μ (S⊕T))

/-- One common positive chemical and ionic penalty for every non-neutral
occupancy, including empty sites, physical two-electron states and
arbitrary higher occupancies. Both half-repulsion and the shifted
one-body terms are genuine compact spatial wave integrals and all
spectator coordinates may remain entangled. -/
theorem actual_london_ionic_spectator_chemical (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃θ c:ℝ,0<θ ∧ θ<1/2 ∧ 0<c ∧
    ∀(U V:Type v)[Fintype U][DecidableEq U][Fintype V][DecidableEq V],
    Fintype.card U≠1→∀F:((U⊕V)→E)→ℝ,ContDiff ℝ 1 F→HasCompactSupport F→∀σ:U→Fin 2,
    (∀i j:U,i≠j→σ i=σ j→∀q:(U⊕V)→E,F (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k))= -F q)→
    (θ*((Fintype.card U:ℝ)-1)+c*|((Fintype.card U:ℝ)-1)|)*
      (∫q:(U⊕V)→E,(F q)^2 ∂londonManyMeasure μ (U⊕V))≤
      londonAssignedIonicOneBody μ b F+londonAssignedIonicHalfRepulsion μ F:=by
  obtain ⟨γ,hγ,hPauli⟩:=actual_london_ionic_spectator_pauli_gap μ hDim b
  obtain ⟨ε,hε,hPair⟩:=actual_london_pair_spectator_core_gap μ hDim b
  obtain ⟨θ,c,hθ,hθ1,hc,hChemical⟩:=actual_london_ionic_chemical_from_positive_gaps hγ hε
  refine ⟨θ,c,hθ,hθ1,hc,?_⟩
  intro U V _ _ _ _ hn F hF hFS σ hAnti
  let ν:=londonManyMeasure μ (U⊕V)
  let m:=∫q:(U⊕V)→E,(F q)^2 ∂ν
  let A:=fun i:U=>∫q:(U⊕V)→E,londonOneBodySiteDensity b F q (Sum.inl i) ∂ν
  let B:=fun i j:U=>∫q:(U⊕V)→E,‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹*(F q)^2 ∂ν
  let H0:=londonAssignedIonicOneBody μ b F
  let H1:=londonAssignedIonicHalfRepulsion μ F
  have hm:0≤m:=integral_nonneg (fun _=>sq_nonneg _)
  have hB0(i j:U):0≤B i j:=integral_nonneg (fun _=>by positivity)
  have hBs(i j:U):B i j=B j i:=by
    unfold B
    apply integral_congr_ae
    filter_upwards [] with q
    rw [norm_sub_rev (q (Sum.inl i)) (q (Sum.inl j))]
  have hBd(i:U):B i i=0:=by unfold B;simp
  have hH1:0≤H1:=mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hB0 i j)))
  apply hChemical (Fintype.card U) m (H0+H1) hm
  · intro h0
    haveI:IsEmpty U:=Fintype.card_eq_zero_iff.mp h0
    simp [H0,H1,londonAssignedIonicOneBody,londonAssignedIonicHalfRepulsion]
  · intro h1; exact (hn h1).elim
  · intro h2
    have hCard:(Finset.univ:Finset U).card=2:=h2
    obtain ⟨i,j,hij,hUniv⟩:=Finset.card_eq_two.mp hCard
    have h0:H0=A i+A j:=by
      unfold H0 londonAssignedIonicOneBody
      change (∑k:U,A k)=_
      rw [hUniv,Finset.sum_pair hij]
    have h1:H1=(1/2:ℝ)*B i j:=by
      unfold H1 londonAssignedIonicHalfRepulsion
      change (1/4:ℝ)*(∑k:U,∑l:U,B k l)=_
      have H:(∑k:U,∑l:U,B k l)=B i j+B j i:=by
        rw [hUniv,Finset.sum_pair hij,Finset.sum_pair hij,Finset.sum_pair hij,hBd i,hBd j]
        ring
      rw [H,hBs j i];ring
    have H:=hPair (U⊕V) F hF hFS (Sum.inl i) (Sum.inl j) (fun h=>hij (Sum.inl.inj h))
    have hRep:(∫q:(U⊕V)→E,(1/2:ℝ)*‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹*(F q)^2 ∂ν)=(1/2:ℝ)*B i j:=by
      unfold B
      rw [←integral_const_mul]
      apply integral_congr_ae;filter_upwards [] with q;ring
    change ε*m≤A i+A j+(∫q:(U⊕V)→E,(1/2:ℝ)*‖q (Sum.inl i)-q (Sum.inl j)‖⁻¹*(F q)^2 ∂ν) at H
    rw [hRep] at H
    rw [h0,h1]
    exact H
  · intro h3
    have H:=hPauli U V F hF hFS σ hAnti
    exact H.trans (le_add_of_nonneg_right hH1)

#print axioms actual_london_ionic_spectator_chemical
end
end LondonLower
