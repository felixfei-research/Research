import ScottTFExistenceFromWeakCompactness
import ScottPhysicalScottFromIvriiTFVariational

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators InnerProductSpace LinearPMap
local notation "X" => Space 3
set_option maxHeartbeats 1600000

/-- Physical Strong Scott comparison with actual fixed-mass TF minimizer
constructed by the formalized direct method from generic L5/3 weak
subsequence compactness. The constructed density is returned; the
cited Ivrii comparisons and hydrogen spectral/profile estimates remain
explicit inputs. Not an unconditional physical theorem. -/
theorem actual_ground_scott_from_generic_weak_subsequence
    (hCompact:GenericLpWeakSubsequence)
    (uH:ℕ→(actualHydrogenHamiltonian 1 (0:X)).domain)(μ:ℕ→ℝ)
    (hμ:∀ j,0≤μ j)
    (heH:∀ j,actualHydrogenHamiltonian 1 0 (uH j)=(-(μ j:ℂ)) • ((uH j):Lp ℂ 2 (volume:Measure X)))
    (d:X→ℝ)(hs:∀ x,HasSum (fun j=>hydrogenEigenDensity (uH j) x) (d x))
    {q c C H T χ:ℝ}(hq:0<q)(hc:0<c)(hC:0<C)(hH:0≤H)(hχ:0<χ)
    (hd:∀ x,c*(1+‖x‖)^(-(3:ℝ)/2)≤d x ∧ d x≤C*(1+‖x‖)^(-(3:ℝ)/2))
    (hdm:Measurable d)(tail:HydrogenTailInput d H T):
    ∃ c₀ C₀ B₀:ℝ,0<c₀ ∧ 0<C₀ ∧ 0<B₀ ∧ ∀ {k n s M:ℕ}
      (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
      (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(α:Fin M→ℝ),
      0<M→(∀ j,q≤α j)→(∀ j,α j≤1)→(∑ j,α j)≤1→
      ∀ {Z ε κ δ A:ℝ},1≤Z→0<ε→κ≤(1:ℝ)/100→0≤δ→0<A→
      ∀ (E:ℝ),
      let charges:=fun j=>α j*Z
      ∀ (hE:∀ w:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain,
        (w:PhysicalDensityL k n s)∈fermionicSector (tagProductIndex e idx)→
        ‖(w:PhysicalDensityL k n s)‖=1→
        E≤(⟪(w:PhysicalDensityL k n s),molecularHamiltonian (tagProductIndex e idx) R charges w⟫_ℂ).re)
      (v:(fermionicMolecularHamiltonian (s:=s) (tagProductIndex e idx) R charges).domain),
      fermionicMolecularHamiltonian (tagProductIndex e idx) R charges v=
        (E:ℂ) • (v:fermionicSector (s:=s) (tagProductIndex e idx))→
      64≤Z^((1:ℝ)/20)→10≤Z^((11:ℝ)/25)→T≤q*Z^((1:ℝ)/20)→
      (∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j))→
      (∀ i j,i≠j→Z^(-(1:ℝ)/3)≤dist (R i) (R j))→
      ∀ N:ℝ,χ*Z≤N→N≤(∑ j,α j*Z)→
      ∃ tf:X→ℝ,TFDensity tf ∧ (∫ x,tf x)=N ∧
      (∀ f:X→ℝ,TFDensity f→(∫ x,f x)=N→tfPhysicalEnergy R α Z tfPhysicalKineticCoeff tf≤tfPhysicalEnergy R α Z tfPhysicalKineticCoeff f) ∧
      (let rho:=groundContinuousDensity e idx R charges v
       let model:=fun j=>hydrogenPhysicalModel d (charges j) (R j)
       IvriiInnerCorollaryInput rho model R Z κ δ A→
       IvriiOuterFirstBranchInput rho tf R Z δ A→
       let B:=tfScreenChemicalConst M χ tfPhysicalKineticCoeff
       let D:=max (ivriiInnerAdapterCoeff A) (ivriiOuterAdapterCoeff A B H)
       let Q:=comparisonCoeff ((physicalHolderCoeff 2 (by norm_num)*rawMassUniformCoeff B₀ D+C₀)/c₀) (D/c₀)*Z^(-finalExponent ε)
       ∀ m p,dist p (R m)≤coreRadius Z ε→
         |rho p/model m p-1|≤Q ∧ (Q<1→0<rho p)):=by
  obtain ⟨c₀,C₀,B₀,hc₀,hC₀,hB₀,hTheo⟩:=actual_ground_scott_from_ivrii_tf_variational uH μ hμ heH d hs hq hc hC hH hχ hd hdm tail
  refine ⟨c₀,C₀,B₀,hc₀,hC₀,hB₀,?_⟩
  intro k n s M e idx R α hM ha ha1 hTot Z ε κ δ A hZ hε hκ hδ hA E
  dsimp only
  intro hE v he hLarge hLargeInner hTailLarge hSepCore hSep N hNlo hNcharge
  have hZ0:0<Z:=zero_lt_one.trans_le hZ
  have hN0:0≤N:=(mul_nonneg hχ.le hZ0.le).trans hNlo
  have hNZ:N≤Z:=by
    calc
      _≤_:=hNcharge
      _=(∑ j,α j)*Z:=by rw [Finset.sum_mul]
      _≤1*Z:=mul_le_mul_of_nonneg_right hTot hZ0.le
      _=_:=one_mul _
  obtain ⟨tf,htf,hm,hMin⟩:=tf_fixed_minimizer_from_generic_weak_subsequence R α hZ0 tf_physical_kinetic_coeff_pos
    (fun j=>hq.le.trans (ha j)) hTot hN0 hNcharge hCompact
  refine ⟨tf,htf,hm,hMin,?_⟩
  exact hTheo e idx R α hM ha ha1 hTot hZ hε hκ hδ hA E hE v he
    hLarge hLargeInner hTailLarge hSepCore hSep tf htf.meas htf.nonneg htf.int htf.lp
    (hm.symm ▸ hNlo) (hm.symm ▸ hNZ)
    (fun g hgM hgN hgI hgLp hgMass=>hMin g ⟨hgN,hgM,hgI,hgLp⟩ (hgMass.trans hm))

end
end ScottKinetic
#print axioms ScottKinetic.actual_ground_scott_from_generic_weak_subsequence
