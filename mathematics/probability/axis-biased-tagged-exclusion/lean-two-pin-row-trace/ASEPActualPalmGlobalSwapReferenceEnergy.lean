import ASEPActualPalmLocalPlaquetteSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualGlobalReferenceExchangeEnergy (g:GlobalCloudL2):ℝ≥0∞:=
  ∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n)

theorem actualGlobalSwapMassExact (g:GlobalCloudL2) (a b:Site):
    ENNReal.ofReal (‖actualCloudPermutationLp (Equiv.swap a b) g-g‖^2)=∑'n:ℕ,actualBondEnergy n g a b:=by
  rw [actualGlobalCloudL2_mass,actualPalmBondSumCloudDisintegration]
  apply tsum_congr
  intro B
  rw [lp.coeFn_sub]
  change ENNReal.ofReal (‖g (B.map (Equiv.swap a b).symm.toEmbedding)-g B‖^2)=_
  rw [Equiv.symm_swap]
  rfl

theorem actualGlobalReferenceExchangeEnergyByBonds (g:GlobalCloudL2):
    actualGlobalReferenceExchangeEnergy g=∑'e:Site×Site,
      if neighbor e.1 e.2 then ENNReal.ofReal (‖actualCloudPermutationLp (Equiv.swap e.1 e.2) g-g‖^2) else 0:=by
  unfold actualGlobalReferenceExchangeEnergy
  have h (n:ℕ):complexExchangeEnergy n (actualCloudDegreeRestriction g n)=
     ∑'e:Site×Site,if neighbor e.1 e.2 then actualBondEnergy n g e.1 e.2 else 0:=by
    unfold complexExchangeEnergy
    rw [ENNReal.tsum_prod (f:=fun (e:Site×Site) (B:Finset Site)=>if neighbor e.1 e.2 ∧ B.card=n then ENNReal.ofReal (‖actualCloudDegreeRestriction g n B-actualCloudDegreeRestriction g n (swapSet e.1 e.2 B)‖^2) else 0)]
    apply tsum_congr;intro e
    by_cases he:neighbor e.1 e.2
    · rw [if_pos he,←actualBondDegreeRestriction g n]
      simp [he,actualBondEnergy]
    · simp [he]
  simp_rw [h]
  rw [ENNReal.tsum_comm]
  apply tsum_congr;intro e
  by_cases he:neighbor e.1 e.2
  · simp only [he,if_true]
    exact (actualGlobalSwapMassExact g e.1 e.2).symm
  · simp [he]

theorem actualFiniteGlobalSwapMass {ι:Type*} (I:Finset ι) (a b:ι→Site)
    (hi:Set.InjOn (fun i=>(a i,b i)) I) (hn:∀i∈I,neighbor (a i) (b i)) (g:GlobalCloudL2):
    ENNReal.ofReal (∑i∈I,‖actualCloudPermutationLp (Equiv.swap (a i) (b i)) g-g‖^2)≤actualGlobalReferenceExchangeEnergy g:=by
  rw [actualGlobalReferenceExchangeEnergyByBonds,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  let T:=fun i:ι=>(a i,b i)
  let F:=fun e:Site×Site=>if neighbor e.1 e.2 then ENNReal.ofReal (‖actualCloudPermutationLp (Equiv.swap e.1 e.2) g-g‖^2) else 0
  have h:∑i∈I,ENNReal.ofReal (‖actualCloudPermutationLp (Equiv.swap (a i) (b i)) g-g‖^2)=∑i∈I,F (T i):=by
    apply Finset.sum_congr rfl;intro i hi'
    simp [T,F,hn i hi']
  rw [h,←Finset.sum_image hi]
  exact ENNReal.sum_le_tsum (I.image T)

#print axioms actualGlobalReferenceExchangeEnergyByBonds
#print axioms actualFiniteGlobalSwapMass
end
end ASEPTwoPin
