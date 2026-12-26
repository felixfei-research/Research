import LondonActualSiteFockReadout
namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonSiteFreeEnergy (home:ι→S)(F:LondonSiteOccupation home→ℝ)(a:ι→ℝ):ℝ:=
  ∑ c:LondonSiteOccupation home,(∑i:ι,if c.val (home i)=some i then a i else 0)*(F c)^2

def londonSitePairTransfer (home:ι→S)(F:LondonSiteOccupation home→ℝ)(i j:ι):ℝ:=
  if h:home i≠home j then
    ∑c:LondonSiteOccupation home,if c.val (home i)=none ∧ c.val (home j)=none then
      F (londonSiteExcitePair home c i j h)*F c else 0
  else 0

def londonSitePairEnergy (home:ι→S)(F:LondonSiteOccupation home→ℝ)(K:ι→ι→ℝ):ℝ:=
  ∑i:ι,∑j:ι,K i j*londonSitePairTransfer home F i j

/-- True physical coefficient readout for all extracted pair creation
blocks; same-site entries vanish in the physical pair matrix. -/
theorem actual_london_site_fock_pair_energy (home:ι→S)(F:LondonSiteOccupation home→ℝ)
    (K:ι→ι→ℝ)(hZero:∀i j,home i=home j→K i j=0):
    pairCreationForm K (fun i=>londonFockAnnihilate i (londonFockLift home F))
      (fun i=>londonFockCreate i (londonFockLift home F))=londonSitePairEnergy home F K:=by
  unfold pairCreationForm londonSitePairEnergy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:home i=home j
  · rw [hZero i j h,zero_mul,zero_mul]
  · rw [actual_london_site_fock_pair_readout home F i j h]
    unfold londonSitePairTransfer
    simp [h]

/-- Positive-square lower bound on every finite physical neutral tensor
coefficient vector, with no CCR or pair-creation readout assumptions.
The local energies and actual two-vacuum/two-excitation transitions are
literal physical configuration sums. -/
theorem actual_london_finite_site_neutral_lower (home:ι→S)(F:LondonSiteOccupation home→ℝ)
    (a:ι→ℝ)(K:ι→ι→ℝ)
    {g κ α δ:ℝ}(hg:0<g)(hκ:0≤κ)(ha0:∀i,0≤a i)(ha:∀i,g≤α*a i)
    (hBudget:(1+(κ/(2*g))^2)*α≤1-δ)
    (hSym:∀i j,K i j=K j i)(hZero:∀i j,home i=home j→K i j=0)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q)):
    -euclidSq F*(1/2:ℝ)*(∑ i,∑ j,(K i j)^2/(α*a i+α*a j))≤
      (1-δ)*londonSiteFreeEnergy home F a+londonSitePairEnergy home F K:=by
  let G:=londonFockLift home F
  let b:=fun i=>londonFockAnnihilate i G
  let cr:=fun i=>londonFockCreate i G
  have hMass:=actual_london_site_fock_mass home F
  have hCCR:=actual_london_fock_CCR G hMass.2.1
  have hm:0≤euclidSq G:=by
    unfold euclidSq
    exact Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have H:=actual_finite_neutral_lower a K hg hκ hm ha0 ha hBudget hSym hK b cr hCCR.1 hCCR.2
  change _≤(1-δ)*modeEnergy a (fun i=>londonFockAnnihilate i (londonFockLift home F))+
    pairCreationForm K (fun i=>londonFockAnnihilate i (londonFockLift home F))
      (fun i=>londonFockCreate i (londonFockLift home F)) at H
  have hMassEq:euclidSq G=euclidSq F:=hMass.1
  rw [hMassEq,actual_london_site_fock_free_energy home F a,actual_london_site_fock_pair_energy home F K hZero] at H
  exact H

#print axioms actual_london_site_fock_pair_energy
#print axioms actual_london_finite_site_neutral_lower
end
end LondonLower
