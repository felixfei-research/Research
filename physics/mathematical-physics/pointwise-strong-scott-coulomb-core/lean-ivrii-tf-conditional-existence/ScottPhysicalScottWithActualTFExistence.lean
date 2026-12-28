import ScottLpWeakSubsequenceActual
namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators InnerProductSpace LinearPMap
local notation "X" => Space 3
set_option maxHeartbeats 1600000

/-- Actual mass-capped TF existence: all prior generic compactness and
TF-specific variational requirements are proved, not assumed. -/
theorem tf_relaxed_minimizer_actual {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    {Z k N:ℝ}(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)(hN:0≤N)(hNZ:N≤Z):
    ∃ g:X→ℝ,TFDensity g ∧ (∫ x,g x)≤N ∧
      ∀ h:X→ℝ,TFDensity h→(∫ x,h x)≤N→tfPhysicalEnergy R α Z k g≤tfPhysicalEnergy R α Z k h:=
  tf_relaxed_minimizer_from_generic_weak_subsequence R α hZ hk ha hTot hN hNZ sc_generic_Lp_weak_subsequence_actual

/-- Actual mass-preserving TF minimizer at or below total charge. -/
theorem tf_fixed_minimizer_actual {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    {Z k N:ℝ}(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)(hN:0≤N)
    (hcharge:N≤∑ j,α j*Z):
    ∃ g:X→ℝ,TFDensity g ∧ (∫ x,g x)=N ∧
      ∀ h:X→ℝ,TFDensity h→(∫ x,h x)=N→tfPhysicalEnergy R α Z k g≤tfPhysicalEnergy R α Z k h:=
  tf_fixed_minimizer_from_generic_weak_subsequence R α hZ hk ha hTot hN hcharge sc_generic_Lp_weak_subsequence_actual

/-- Physical Strong Scott comparison with actual TF minimizing density:
generic weak subsequential compactness is now derived within the native
kernel and no longer imposed. The remaining physical Ivrii and hydrogen
inputs are unchanged and explicit, so this is not an unconditional full
Strong Scott theorem. -/
theorem actual_ground_scott_with_actual_tf_existence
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
         |rho p/model m p-1|≤Q ∧ (Q<1→0<rho p)) := 
  actual_ground_scott_from_generic_weak_subsequence sc_generic_Lp_weak_subsequence_actual
    uH μ hμ heH d hs hq hc hC hH hχ hd hdm tail

end
end ScottKinetic
#print axioms ScottKinetic.tf_relaxed_minimizer_actual
#print axioms ScottKinetic.tf_fixed_minimizer_actual
#print axioms ScottKinetic.actual_ground_scott_with_actual_tf_existence
