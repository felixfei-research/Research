import ScottTFMinimizingSequence

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1600000

/-- The one external functional-analysis input: ordinary weak sequential
compactness of bounded real L5/3 sequences on Euclidean 3-space,
expressed with measurable representatives and all L5/2 test pairings.
No TF functional, mass, positivity, energy or screening condition
appears in this statement. -/
def GenericLpWeakSubsequence : Prop:=
  ∀ (u:ℕ→X→ℝ)(K:ℝ), (∀ n,Measurable (u n))→
    (∀ n,MemLp (u n) (ENNReal.ofReal (5/3:ℝ)) volume)→
    (∀ n,(∫ x,‖u n x‖^((5:ℝ)/3))^((3:ℝ)/5)≤K)→
    ∃ (φ:ℕ→ℕ)(f:X→ℝ),StrictMono φ ∧ Measurable f ∧
      MemLp f (ENNReal.ofReal (5/3:ℝ)) volume ∧ TFWeakTests (fun n=>u (φ n)) f

/-- Conditional direct-method existence for the actual physical TF
mass-capped problem. The sole compactness input is the stated generic
Lp weak-subsequence theorem; bounded minimizing sequence, feasibility of
weak limit, and lower semicontinuity of all literal energy terms have
been proved in preceding modules. -/
theorem tf_relaxed_minimizer_from_generic_weak_subsequence {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    {Z k N:ℝ}(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)(hN:0≤N)(hNZ:N≤Z)
    (hCompact:GenericLpWeakSubsequence):
    ∃ g:X→ℝ,TFDensity g ∧ (∫ x,g x)≤N ∧
      ∀ h:X→ℝ,TFDensity h→(∫ x,h x)≤N→tfPhysicalEnergy R α Z k g≤tfPhysicalEnergy R α Z k h:=by
  obtain ⟨u,hu,hm,hkin,hE⟩:=tf_capped_minimizing_sequence R α hZ hk ha hTot hN hNZ
  let K:=tfKineticBudgetConst k*Z^((7:ℝ)/5)
  have hNorm:∀ n,(∫ x,‖u n x‖^((5:ℝ)/3))^((3:ℝ)/5)≤K:=by
    intro n
    have E:(fun x=>‖u n x‖^((5:ℝ)/3))=fun x=>u n x^((5:ℝ)/3):=by funext x; rw [Real.norm_of_nonneg ((hu n).nonneg x)]
    rw [E]
    exact hkin n
  obtain ⟨φ,f,hφ,hfM,hfLp,hweak⟩:=hCompact u K (fun n=>(hu n).meas) (fun n=>(hu n).lp) hNorm
  obtain ⟨g,hg,_,hgM,hgW⟩:=tf_weak_limit_feasible (fun n=>hu (φ n)) hfM hfLp (fun n=>hm (φ n)) hweak
  have hL:=tf_physical_weak_energy_lower R α Z (fun n=>hu (φ n)) hg hk.le (fun n=>hm (φ n)) hgM
    (fun n=>hkin (φ n)) hgW (hE.comp hφ.tendsto_atTop)
  let S:=tfCappedEnergySet R α Z k N
  have hb:BddBelow S:=by
    refine ⟨-(Z*((tfKineticBudgetConst k*tfNearConst+1)*Z^((4:ℝ)/3))),?_⟩
    intro e he
    obtain ⟨h,hh,hM,hEq⟩:=he
    rw [hEq]
    exact tf_physical_energy_lower_bound R α hZ hk ha hTot hh (hM.trans hNZ)
  refine ⟨g,hg,hgM,?_⟩
  intro h hh hM
  exact hL.trans (csInf_le hb (show tfPhysicalEnergy R α Z k h∈S from ⟨h,hh,hM,rfl⟩))

/-- At or below total positive nuclear charge, the conditional relaxed
minimizer saturates its mass and solves the actual fixed-mass TF
problem. No extra model-specific existence, mass-saturation, Euler
or lower-semicontinuity hypotheses are assumed. Generic Lp weak
sequential compactness remains the explicit external input. -/
theorem tf_fixed_minimizer_from_generic_weak_subsequence {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    {Z k N:ℝ}(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)(hN:0≤N)
    (hcharge:N≤∑ j,α j*Z)(hCompact:GenericLpWeakSubsequence):
    ∃ g:X→ℝ,TFDensity g ∧ (∫ x,g x)=N ∧
      ∀ h:X→ℝ,TFDensity h→(∫ x,h x)=N→tfPhysicalEnergy R α Z k g≤tfPhysicalEnergy R α Z k h:=by
  have hNZ:N≤Z:=by
    calc
      _≤_:=hcharge
      _=(∑ j,α j)*Z:=by rw [Finset.sum_mul]
      _≤1*Z:=mul_le_mul_of_nonneg_right hTot hZ.le
      _=_:=one_mul _
  obtain ⟨g,hg,hm,hMin⟩:=tf_relaxed_minimizer_from_generic_weak_subsequence R α hZ hk ha hTot hN hNZ hCompact
  have hSat:=tf_relaxed_minimizer_mass_saturation R α Z k N hg hm hcharge hMin
  exact ⟨g,hg,hSat,fun h hh hm=>hMin h hh hm.le⟩

end
end ScottKinetic
#print axioms ScottKinetic.tf_relaxed_minimizer_from_generic_weak_subsequence
#print axioms ScottKinetic.tf_fixed_minimizer_from_generic_weak_subsequence
