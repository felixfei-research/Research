import LondonActualWeightedChargeEntries
import LondonActualUniformChargeLedger
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 60000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T I P:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype I][DecidableEq I][Fintype P][DecidableEq P]

def londonGroupedNuclei (y:S→E)(Y:P→E):S⊕P→E:=Sum.elim y Y
def londonGroupedOrigins (y:S→E)(Y:P→E)(home:T→Option P):S⊕T→E:=Sum.elim y (fun t=>(home t).elim 0 Y)
def londonGroupedElectrons (y:S→E)(Y:P→E)(home:T→Option P)(q:(S⊕T)→E):S⊕T→E:=
  fun a=>londonGroupedOrigins y Y home a+q a
def londonGroupedMixedEntry (y:S→E)(Y:P→E)(home:T→Option P)(i:S)(j:P⊕T)(q:(S⊕T)→E):ℝ:=
  londonDefectWeight j*(londonCoulombKernel (y i) (londonDefectLocation Y (londonDefectAssignedPosition Y home q) j) -
    londonCoulombKernel (y i+q (Sum.inl i)) (londonDefectLocation Y (londonDefectAssignedPosition Y home q) j))
def londonGroupedMixedDensity (y:S→E)(Y:P→E)(home:T→Option P)(q:(S⊕T)→E):ℝ:=
  ∑i:S,∑j:P⊕T,londonGroupedMixedEntry y Y home i j q
def londonGroupedCrossDensity (Y:P→E)(home:T→Option P)(q:(S⊕T)→E):ℝ:=
  londonDefectCross home (fun j k=>londonCoulombKernel (londonDefectLocation Y (londonDefectAssignedPosition Y home q) j)
    (londonDefectLocation Y (londonDefectAssignedPosition Y home q) k))
def londonGroupedReserveDensity (Y:P→E)(home:T→Option P)(q:(S⊕T)→E):ℝ:=
  ∑i:P,londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i
def londonGroupedShellDensity (home:T→Option P)(U:S→E→ℝ)(W:P→E→ℝ)(V:E→ℝ)(q:(S⊕T)→E):ℝ:=
  (∑i:S,U i (q (Sum.inl i)))+(∑i:P,londonDefectShellDensity home (some i) (W i) q)+londonDefectShellDensity home none V q

theorem actual_london_grouped_mixed_integrable (hDim:Module.finrank ℝ E=3)(y:S→E)(Y:P→E)(home:T→Option P)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (i:S)(j:P⊕T):
    londonSpinWeightIntegrable μ Ψ (londonGroupedMixedEntry y Y home i j):=by
  let a:=londonGroupedOrigins y Y home
  let Z:=londonGroupedNuclei y Y
  let k:(S⊕P)⊕(S⊕T):=j.elim (fun k=>Sum.inl (Sum.inr k)) (fun k=>Sum.inr (Sum.inr k))
  have h1:=actual_london_weighted_charge_entry μ hDim Z a Ψ hΨ hΨS (Sum.inl (Sum.inl i)) k
  have h2:=actual_london_weighted_charge_entry μ hDim Z a Ψ hΨ hΨS (Sum.inr (Sum.inl i)) k
  have H:=london_spin_weighted_const_mul_integrable μ Ψ _ (londonDefectWeight j)
    (london_spin_weighted_sub_integrable μ Ψ _ _ h1 h2)
  cases j <;> exact H

theorem actual_london_grouped_own_integrable (hDim:Module.finrank ℝ E=3)(Y:P→E)(home:T→Option P)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (i:P):
    londonSpinWeightIntegrable μ Ψ (londonIonicAttractionDensity Y home i):=by
  unfold londonIonicAttractionDensity
  apply london_spin_weighted_sum_integrable
  intro t _
  by_cases h:home t=some i
  · simp only [h,if_true,londonDefectAssignedPosition,Option.elim_some]
    exact london_spin_weighted_nuclear_integrable μ hDim Ψ hΨ hΨS (Sum.inr t) (Y i) (Y i)
  · simp only [h,if_false];exact london_weight_integrable_const μ Ψ hΨ hΨS 0

/-- Exact integrated grouped Hamiltonian. The reserve is paid only
once in the field and once in the ion, while all local shell and
reference shifts are counted exactly once. -/
theorem actual_london_grouped_energy_readout (hDim:Module.finrank ℝ E=3)(b:I→E)(y:S→E)(Y:P→E)(home:T→Option P)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (U:S→E→ℝ)(W:P→E→ℝ)(V:E→ℝ)(hU:∀i,Continuous (U i))(hW:∀i,Continuous (W i))(hV:Continuous V)(e:S→ℝ)
    (hCross:londonSpinWeightIntegrable μ Ψ (londonGroupedCrossDensity Y home))
    (hReserve:∀i:P,londonSpinWeightIntegrable μ Ψ (fun q=>londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i)):
    let m:=londonSpinfulMass μ Ψ
    let H0:=londonSpinfulAssignedNeutralShiftedForm μ b U e Ψ
    let NN:=londonSpinfulAssignedNeutralCoulomb μ y Ψ
    let energy:=londonSpinfulLiteralEnergy μ b (fun q=>londonLiteralCoulombPotential (londonGroupedNuclei y Y)
      (londonGroupedElectrons y Y home q)-londonGroupedShellDensity home U W V q) Ψ
    energy+((Fintype.card (S⊕T):ℝ)/2)*m=
      (∑i:S,e i)*m+H0+NN+londonSpinWeighted μ Ψ (londonGroupedMixedDensity y Y home)+
      londonSpinWeighted μ Ψ (londonGroupedCrossDensity Y home)+londonSpinWeighted μ Ψ (londonGroupedReserveDensity Y home)+
      (∑i:P,londonIonicGroupForm μ b Y home W Ψ i)+londonExteriorGroupForm μ b home V Ψ:=by
  intro m H0 NN energy
  let ownN:=fun q:(S⊕T)→E=>∑i:S,‖q (Sum.inl i)‖⁻¹
  let ownI:=fun q:(S⊕T)→E=>∑i:P,londonIonicAttractionDensity Y home i q
  let res:=londonGroupedReserveDensity (S:=S) Y home
  let mix:=londonGroupedMixedDensity y Y home
  let cross:=londonGroupedCrossDensity (S:=S) Y home
  let nn:=londonNeutralCrossDensity (T:=T) y
  let shellN:=fun q:(S⊕T)→E=>∑i:S,U i (q (Sum.inl i))
  let shellI:=fun q:(S⊕T)→E=>∑i:P,londonDefectShellDensity home (some i) (W i) q
  let shellF:=londonDefectShellDensity (S:=S) home none V
  let wt:=londonSpinWeighted μ Ψ
  let intg:=londonSpinWeightIntegrable μ Ψ
  have hc:=fun σ=>(hΨ σ).continuous
  have hn: intg ownN:=by
    apply london_spin_weighted_sum_integrable
    intro i _
    have H:=london_spin_weighted_nuclear_integrable μ hDim Ψ hc hΨS (Sum.inl i) 0 0
    simpa [londonCoulombKernel,norm_neg] using H
  have hi:intg ownI:=london_spin_weighted_sum_integrable μ _ Ψ _ (fun i _=>actual_london_grouped_own_integrable μ hDim Y home Ψ hc hΨS i)
  have hr:intg res:=london_spin_weighted_sum_integrable μ _ Ψ _ (fun i _=>hReserve i)
  have hm:intg mix:=london_spin_weighted_sum_integrable μ _ Ψ _ (fun i _=>london_spin_weighted_sum_integrable μ _ Ψ _ (fun j _=>actual_london_grouped_mixed_integrable μ hDim y Y home Ψ hc hΨS i j))
  have hnn:=actual_london_neutral_cross_weighted_readout μ hDim y Ψ hc hΨS
  have hsN:intg shellN:=london_spin_weighted_continuous_integrable μ Ψ _ hc hΨS (continuous_finset_sum _ (fun i _=>(hU i).comp (continuous_apply _)))
  have hs(i:P):intg (londonDefectShellDensity (S:=S) home (some i) (W i)):=by
    apply london_spin_weighted_continuous_integrable μ Ψ _ hc hΨS
    exact continuous_finset_sum _ (fun j _=>(hW i).comp (continuous_apply j.1))
  have hsI:intg shellI:=london_spin_weighted_sum_integrable μ _ Ψ _ (fun i _=>hs i)
  have hsF:intg shellF:=by
    apply london_spin_weighted_continuous_integrable μ Ψ _ hc hΨS
    exact continuous_finset_sum _ (fun j _=>hV.comp (continuous_apply j.1))
  have hEq:(fun q:(S⊕T)→E=>londonLiteralCoulombPotential (londonGroupedNuclei y Y) (londonGroupedElectrons y Y home q)-londonGroupedShellDensity home U W V q)=
    (fun q=> (((((nn q-ownN q)-ownI q)+2*res q)+cross q)+mix q)-shellN q-shellI q-shellF q):=by
    funext q
    have hE:londonGroupedElectrons y Y home q=Sum.elim (fun i=>y i+q (Sum.inl i)) (londonDefectAssignedPosition Y home q):=by funext a;cases a <;> rfl
    rw [hE]
    change londonLiteralCoulombPotential (Sum.elim y Y) _ - _ = _
    rw [actual_london_literal_neutral_defect_decomposition,actual_london_literal_defect_decomposition Y (londonDefectAssignedPosition Y home q) home]
    change -ownN q+nn q+(-ownI q+2*res q+cross q)+mix q-(shellN q+shellI q+shellF q)=_
    ring
  have hA:intg (fun q=>nn q-ownN q):=london_spin_weighted_sub_integrable μ Ψ _ _ hnn.1 hn
  have hB:intg (fun q=>nn q-ownN q-ownI q):=london_spin_weighted_sub_integrable μ Ψ _ _ hA hi
  have hR2:=london_spin_weighted_const_mul_integrable μ Ψ res 2 hr
  have hC:intg (fun q=>nn q-ownN q-ownI q+2*res q):=london_spin_weighted_add_integrable μ Ψ _ _ hB hR2
  have hD:intg (fun q=>nn q-ownN q-ownI q+2*res q+cross q):=london_spin_weighted_add_integrable μ Ψ _ _ hC hCross
  have hF:intg (fun q=>nn q-ownN q-ownI q+2*res q+cross q+mix q):=london_spin_weighted_add_integrable μ Ψ _ _ hD hm
  have hG:intg (fun q=>nn q-ownN q-ownI q+2*res q+cross q+mix q-shellN q):=london_spin_weighted_sub_integrable μ Ψ _ _ hF hsN
  have hH:intg (fun q=>nn q-ownN q-ownI q+2*res q+cross q+mix q-shellN q-shellI q):=london_spin_weighted_sub_integrable μ Ψ _ _ hG hsI
  have hEnd:=london_spin_weighted_sub_integrable μ Ψ _ _ hH hsF
  have hRead:energy=londonSpinKineticSub μ b Ψ (id:(S⊕T)→S⊕T)+
     (wt nn-wt ownN-wt ownI+2*wt res+wt cross+wt mix-wt shellN-wt shellI-wt shellF):=by
    unfold energy;rw [hEq,actual_london_literal_energy_components μ b Ψ _ hΨ hΨS hEnd]
    rw [london_spin_weighted_sub μ Ψ _ _ hH hsF,london_spin_weighted_sub μ Ψ _ _ hG hsI,london_spin_weighted_sub μ Ψ _ _ hF hsN,
      london_spin_weighted_add μ Ψ _ _ hD hm,london_spin_weighted_add μ Ψ _ _ hC hCross,london_spin_weighted_add μ Ψ _ _ hB hR2,
      london_spin_weighted_sub μ Ψ _ _ hA hi,london_spin_weighted_sub μ Ψ _ _ hnn.1 hn,london_spin_weighted_const_mul]
  have hK:=actual_london_defect_kinetic_partition μ b home Ψ
  have hN:=actual_london_local_neutral_shifted_readout μ b Ψ U e hc hΨS hU
  rw [actual_london_local_onebody_readout μ hDim b Ψ hΨ hΨS] at hN
  change H0=londonSpinKineticSub μ b Ψ Sum.inl+(Fintype.card S:ℝ)/2*m-wt ownN-wt shellN-(∑i:S,e i)*m at hN
  have hIread:∑i:P,londonIonicGroupForm μ b Y home W Ψ i=
    (∑i:P,londonSpinKineticSub μ b Ψ (Subtype.val:Subtype (londonDefectSelection (S:=S) home (some i))→S⊕T))+
    ((∑i:P,(londonIonicElectronCount home i:ℝ))/2)*m-wt ownI+wt res-wt shellI:=by
      unfold londonIonicGroupForm; simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_div]
      rw [←london_spin_weighted_finset_sum μ _ Ψ _ (fun i _=>actual_london_grouped_own_integrable μ hDim Y home Ψ hc hΨS i),
        ←london_spin_weighted_finset_sum μ _ Ψ _ (fun i _=>hReserve i),←london_spin_weighted_finset_sum μ _ Ψ _ (fun i _=>hs i)]
      rfl
  have hCount:=actual_london_selected_defect_count (S:=P) (I:=S) home
  simp only [london_defect_selected_card] at hCount
  have hIcard(i:P):Fintype.card {t:T//home t=some i}=londonIonicElectronCount home i:=by rw [Fintype.card_subtype];rfl
  simp_rw [hIcard] at hCount
  have hCount' : (∑i:P,(londonIonicElectronCount home i:ℝ))+(Fintype.card {t:T//home t=none}:ℝ)=(Fintype.card T:ℝ):=by exact_mod_cast hCount
  have hNN:NN=wt nn:=hnn.2
  rw [hRead,hN,hNN,hIread]
  change _= _+_+_+wt mix+wt cross+wt res+_+_
  unfold londonExteriorGroupForm
  rw [Fintype.card_sum,Nat.cast_add]
  change _=_+_+_+_+_+_+_+(londonSpinKineticSub μ b Ψ (Subtype.val:Subtype (londonDefectSelection (S:=S) home none)→S⊕T)+(Fintype.card {t:T//home t=none}:ℝ)/2*m-wt shellF)
  rw [hK,Fintype.sum_option]
  linear_combination m/2*hCount'.symm
#print axioms actual_london_grouped_mixed_integrable
#print axioms actual_london_grouped_energy_readout
end
end LondonLower
