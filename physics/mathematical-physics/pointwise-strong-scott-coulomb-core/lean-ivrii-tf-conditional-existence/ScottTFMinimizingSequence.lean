import ScottTFWeakFeasible

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1600000

theorem tf_zero_density:TFDensity (fun _:X=>(0:ℝ)):=by
  exact ⟨fun _=>le_rfl,measurable_const,by simp,by simp⟩

theorem tf_zero_energy {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ):
    tfPhysicalEnergy R α Z k (fun _:X=>0)=0:=by
  unfold tfPhysicalEnergy tfHartreeEnergy tfScreen
  simp [Real.zero_rpow (by norm_num:(5/3:ℝ)≠0)]

/-- Finite lower bound of the actual capped-mass energy on the physical
admissible set. The prior kinetic estimate controls every nonpositive
energy trial; positive energy trials need no estimate. -/
theorem tf_physical_energy_lower_bound {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ){Z k:ℝ}
    (hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    {f:X→ℝ}(hf:TFDensity f)(hmass:(∫ x,f x)≤Z):
    -(Z*((tfKineticBudgetConst k*tfNearConst+1)*Z^((4:ℝ)/3)))≤tfPhysicalEnergy R α Z k f:=by
  let A:=(tfKineticBudgetConst k*tfNearConst+1)*Z^((4:ℝ)/3)
  have hK:0≤tfKineticBudgetConst k:=zero_le_one.trans (le_max_left _ _)
  have hC:0≤tfNearConst:=Real.rpow_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le) _
  have hA:0≤A:=mul_nonneg (add_nonneg (mul_nonneg hK hC) zero_le_one) (Real.rpow_nonneg hZ.le _)
  by_cases hE:tfPhysicalEnergy R α Z k f≤0
  · have H:=tf_kinetic_from_energy R α f hf.nonneg hf.meas hf.int hf.lp hZ hk ha hTot hmass hE
    have hS:∀ x:X,tfScreen f x≤A:=by
      intro x
      have P:=tf_screen_from_kinetic_mass f hf.nonneg hf.meas hf.int hf.lp hZ hK hmass H x
      exact (le_abs_self _).trans P
    have hAttr:(∑ j,α j*Z*tfScreen f (R j))≤Z*A:=by
      calc
        _≤∑ j,α j*Z*A:=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hS _) (mul_nonneg (ha j) hZ.le))
        _=(∑ j,α j)*(Z*A):=by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring
        _≤1*(Z*A):=mul_le_mul_of_nonneg_right hTot (mul_nonneg hZ.le hA)
        _=_:=by ring
    have hHart:0≤tfHartreeEnergy f:=by
      unfold tfHartreeEnergy
      exact div_nonneg (integral_nonneg (fun x=>mul_nonneg (hf.nonneg x) (integral_nonneg (fun y=>div_nonneg (hf.nonneg y) dist_nonneg)))) (by norm_num)
    have hKin:0≤k*(∫ x,f x^((5:ℝ)/3)):=mul_nonneg hk.le (integral_nonneg (fun x=>Real.rpow_nonneg (hf.nonneg x) _))
    change -(Z*A)≤_
    unfold tfPhysicalEnergy
    linarith only [hAttr,hHart,hKin]
  · exact (neg_nonpos.mpr (mul_nonneg hZ.le hA)).trans (le_of_lt (lt_of_not_ge hE))

def tfCappedEnergySet {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k N:ℝ):Set ℝ:=
  {E:ℝ|∃ f:X→ℝ,TFDensity f ∧ (∫ x,f x)≤N ∧ E=tfPhysicalEnergy R α Z k f}

theorem tf_capped_zero_mem {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){N:ℝ}(hN:0≤N):
    (0:ℝ)∈tfCappedEnergySet R α Z k N:=by
  exact ⟨(fun _:X=>0),tf_zero_density,by simpa using hN,(tf_zero_energy R α Z k).symm⟩

/-- An actual uniformly kinetic-bounded minimizing sequence for the
mass-capped physical TF energy. Its elements have nonpositive energy
and prescribed mass cap, and their energy tends to the finite infimum. -/
theorem tf_capped_minimizing_sequence {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ){Z k N:ℝ}
    (hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)(hN:0≤N)(hNZ:N≤Z):
    ∃ u:ℕ→X→ℝ,(∀ n,TFDensity (u n)) ∧ (∀ n,(∫ x,u n x)≤N) ∧
      (∀ n,tfKineticNorm (u n)≤tfKineticBudgetConst k*Z^((7:ℝ)/5)) ∧
      Tendsto (fun n=>tfPhysicalEnergy R α Z k (u n)) atTop (𝓝 (sInf (tfCappedEnergySet R α Z k N))):=by
  let S:=tfCappedEnergySet R α Z k N
  have h0:(0:ℝ)∈S:=tf_capped_zero_mem R α Z k hN
  have hb:BddBelow S:=by
    refine ⟨-(Z*((tfKineticBudgetConst k*tfNearConst+1)*Z^((4:ℝ)/3))),?_⟩
    intro e he
    obtain ⟨f,hf,hm,heq⟩:=he
    rw [heq]
    exact tf_physical_energy_lower_bound R α hZ hk ha hTot hf (hm.trans hNZ)
  have hs:sInf S≤0:=csInf_le hb h0
  have H:∀ n:ℕ,∃ f:X→ℝ,TFDensity f ∧ (∫ x,f x)≤N ∧
    tfPhysicalEnergy R α Z k f≤0 ∧ tfPhysicalEnergy R α Z k f<sInf S+1/((n:ℝ)+1):=by
    intro n
    have hpos:0<1/((n:ℝ)+1):=by positivity
    obtain ⟨e,he,hlt⟩:=exists_lt_of_csInf_lt (show S.Nonempty from ⟨0,h0⟩) (show sInf S<sInf S+1/((n:ℝ)+1) by linarith)
    obtain ⟨f,hf,hm,heq⟩:=he
    by_cases h:e≤0
    · exact ⟨f,hf,hm,heq ▸ h,heq ▸ hlt⟩
    · have hp:0<e:=lt_of_not_ge h
      exact ⟨fun _:X=>0,tf_zero_density,by simpa using hN,by rw [tf_zero_energy],by rw [tf_zero_energy];exact hp.trans hlt⟩
  choose u hu hm hE hlt using H
  refine ⟨u,hu,hm,?_ ,?_⟩
  · intro n
    exact tf_kinetic_from_energy R α (u n) (hu n).nonneg (hu n).meas (hu n).int (hu n).lp hZ hk ha hTot ((hm n).trans hNZ) (hE n)
  · have HT:Tendsto (fun n:ℕ=>sInf S+1/((n:ℝ)+1)) atTop (𝓝 (sInf S)):=by
      simpa using (tendsto_const_nhds (x:=sInf S)).add tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT
    · exact Filter.Eventually.of_forall (fun n=>csInf_le hb (show tfPhysicalEnergy R α Z k (u n)∈S from ⟨u n,hu n,hm n,rfl⟩))
    · exact Filter.Eventually.of_forall (fun n=>(hlt n).le)

end
end ScottKinetic
#print axioms ScottKinetic.tf_zero_density
#print axioms ScottKinetic.tf_zero_energy
#print axioms ScottKinetic.tf_physical_energy_lower_bound
#print axioms ScottKinetic.tf_capped_minimizing_sequence
