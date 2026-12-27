import ScottRawDensityHolderCell
import ScottPhysicalOriginalDensityHolder
import ScottPhysicalNuclearScaleBudget

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators InnerProductSpace LinearPMap
local notation "X" => Space 3
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
set_option maxHeartbeats 1600000

theorem scaled_continuous_density_local_integrable (rho:X→ℝ)(h:Continuous rho)(p:X)(a:ℝ):
    IntegrableOn (ScottActual.scaledDensity rho p a) (ball (0:X) 4):=by
  have hC:Continuous (ScottActual.scaledDensity rho p a):=by
    unfold ScottActual.scaledDensity
    exact continuous_const.mul (h.comp (continuous_const.add (continuous_const.smul continuous_id)))
  exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall (0:X) 4)).mono_set ball_subset_closedBall

/-- Actual physical ground density relative Scott estimate from
the explicitly stated external local B4 Scott/TF test bounds and
one-body hydrogenic model data. All many-particle Hamiltonian,
cutoff, local density regularity, spin normalization, and
interpolation steps are discharged by native Lean. -/
theorem actual_ground_growing_core_relative
    (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(charges:Fin M→ℝ)(hCharges:∀ j,0≤charges j)
    (model:Fin M→X→ℝ)
    {Z ε κ δ c B A C:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hB:0<B)(hA:0<A)(hC:0<C)(hTotal:(∑ j,charges j)≤Z)
    (E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R charges q⟫_ℂ).re)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain)
    (he:fermionicMolecularHamiltonian (tagProductIndex e idx) R charges u=
      (E:ℂ) • (u:fermionicSector (s:=s) (tagProductIndex e idx)))
    (hOuterGeom:∀ m p,dist p (R m)≤ coreRadius Z ε→innerRadius Z≤dist p (R m)→
      (∀ j,dist p (R m)≤dist p (R j)) ∧ 8*outerScale Z (dist p (R m))≤dist p (R m))
    (data:RawScottModelInputs (groundContinuousDensity e idx R charges u) model R Z ε κ δ c B A C):
    let K:=physicalHolderCoeff 2 (by norm_num)
    ∀ m p,dist p (R m)≤ coreRadius Z ε→
      |groundContinuousDensity e idx R charges u p/model m p-1|≤
        comparisonCoeff ((K*ScottFourier.rawMassUniformCoeff B A+C)/c) (A/c)*Z^(-finalExponent ε):=by
  let rho:=groundContinuousDensity e idx R charges u
  have hz:0<Z:=zero_lt_one.trans_le hZ
  let K:=physicalHolderCoeff 2 (by norm_num)
  have hK:0<K:=physical_holder_coeff_pos 2 (by norm_num)
  have hBudgetPos:0<ScottFourier.rawMassUniformCoeff B A:=by
    unfold ScottFourier.rawMassUniformCoeff
    exact add_pos hB (mul_pos hA (by linarith [innerCoeff_pos]))
  have hKC:0<K*ScottFourier.rawMassUniformCoeff B A+C:=add_pos (mul_pos hK hBudgetPos) hC
  have hI:∀ p a,IntegrableOn (scaledDensity rho p a) (ball (0:X) 4):=
    scaled_continuous_density_local_integrable rho (ground_continuous_density_cont e idx R charges u)
  have hInner:∀ m p,dist p (R m)≤ coreRadius Z ε→dist p (R m)≤ innerRadius Z→
      PhysicalDensityHolder (scaledDensity rho p (1/Z)) K:=by
    intro m p hp hi
    exact original_ground_scaled_density_holder e idx R charges hCharges E hE u he 2 (by norm_num) (one_div_pos.mpr hz) p (Or.inl ((physical_inner_nuclear_budget charges hz hTotal).trans (by norm_num)))
  have hOuter:∀ m p,dist p (R m)≤ coreRadius Z ε→innerRadius Z≤dist p (R m)→
      PhysicalDensityHolder (scaledDensity rho p (outerScale Z (dist p (R m)))) K:=by
    intro m p hp hlo
    have hℓ:0<dist p (R m):=(Real.rpow_pos_of_pos hz _).trans_le hlo
    have ha:0<outerScale Z (dist p (R m)):=Real.sqrt_pos.2 (div_pos hℓ hz)
    obtain ⟨hNear,hSmall⟩:=hOuterGeom m p hp hlo
    exact original_ground_scaled_density_holder e idx R charges hCharges E hE u he 2 (by norm_num) ha p (Or.inr (physical_outer_nuclear_budget R charges hCharges hz hℓ hTotal p hNear hSmall))
  have hRaw:=growing_core_raw_from_physical_holder rho model R hZ hε hκ hδ hc hA.le hK.le hI hInner hOuter data
  exact actual_growing_core_strong_scott_relative_raw rho model R hZ hε hκ hδ hc hKC hA hRaw

theorem actual_ground_growing_core_relative_separated
    (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(charges:Fin M→ℝ)(hCharges:∀ j,0≤charges j)
    (model:Fin M→X→ℝ)
    {Z ε κ δ c B A C:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hB:0<B)(hA:0<A)(hC:0<C)(hTotal:(∑ j,charges j)≤Z)
    (E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R charges q⟫_ℂ).re)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain)
    (he:fermionicMolecularHamiltonian (tagProductIndex e idx) R charges u=
      (E:ℂ) • (u:fermionicSector (s:=s) (tagProductIndex e idx)))
    (hLarge:64≤Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j))
    (data:RawScottModelInputs (groundContinuousDensity e idx R charges u) model R Z ε κ δ c B A C):
    let K:=physicalHolderCoeff 2 (by norm_num)
    ∀ m p,dist p (R m)≤ coreRadius Z ε→
      |groundContinuousDensity e idx R charges u p/model m p-1|≤
        comparisonCoeff ((K*ScottFourier.rawMassUniformCoeff B A+C)/c) (A/c)*Z^(-finalExponent ε):=
  actual_ground_growing_core_relative e idx R charges hCharges model hZ hε hκ hδ hc hB hA hC hTotal E hE u he
    (physical_outer_geometry_from_separation R (zero_lt_one.trans_le hZ) hLarge hSep) data

theorem actual_ground_growing_core_positive_separated
    (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(charges:Fin M→ℝ)(hCharges:∀ j,0≤charges j)
    (model:Fin M→X→ℝ)
    {Z ε κ δ c B A C:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hB:0<B)(hA:0<A)(hC:0<C)(hTotal:(∑ j,charges j)≤Z)
    (E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R charges q⟫_ℂ).re)
    (u:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain)
    (he:fermionicMolecularHamiltonian (tagProductIndex e idx) R charges u=
      (E:ℂ) • (u:fermionicSector (s:=s) (tagProductIndex e idx)))
    (hLarge:64≤Z^((1:ℝ)/20))
    (hSep:∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j))
    (data:RawScottModelInputs (groundContinuousDensity e idx R charges u) model R Z ε κ δ c B A C)
    (hSmall:comparisonCoeff ((physicalHolderCoeff 2 (by norm_num)*ScottFourier.rawMassUniformCoeff B A+C)/c)
      (A/c)*Z^(-finalExponent ε)<1):
    ∀ m p,dist p (R m)≤ coreRadius Z ε→0<groundContinuousDensity e idx R charges u p:=by
  intro m p hp
  have h:=actual_ground_growing_core_relative_separated e idx R charges hCharges model hZ hε hκ hδ hc hB hA hC hTotal E hE u he hLarge hSep data m p hp
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hmodel:0<model m p:=by
    by_cases hi:dist p (R m)≤ innerRadius Z
    · obtain ⟨hlo,_,_,_,_,_,_⟩:=data.inner m p hp hi
      have hL:0<1+Z*dist p (R m):=by positivity
      exact actual_positive_of_scaled_center (one_div_pos.mpr hz)
        ((mul_pos hc (Real.rpow_pos_of_pos hL _)).trans_le hlo)
    · have hhi:innerRadius Z≤dist p (R m):=(lt_of_not_ge hi).le
      obtain ⟨hlo,_,_,_,_,_⟩:=data.outer m p hp hhi
      have hℓ:0<dist p (R m):=(Real.rpow_pos_of_pos hz _).trans_le hhi
      exact actual_positive_of_scaled_center (Real.sqrt_pos.2 (div_pos hℓ hz)) (hc.trans_le hlo)
  have habs:|groundContinuousDensity e idx R charges u p/model m p-1|<1:=h.trans_lt hSmall
  have hpositive:0<groundContinuousDensity e idx R charges u p/model m p:=by
    linarith [(abs_lt.mp habs).1]
  exact (div_pos_iff_of_pos_right hmodel).mp hpositive

end
end ScottKinetic
#print axioms ScottKinetic.scaled_continuous_density_local_integrable
#print axioms ScottKinetic.actual_ground_growing_core_relative

#print axioms ScottKinetic.actual_ground_growing_core_relative_separated

#print axioms ScottKinetic.actual_ground_growing_core_positive_separated
