import ScottPhysicalScottFromIvrii
import ScottTFScreenFromEnergy

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators InnerProductSpace LinearPMap
local notation "X" => Space 3
set_option maxHeartbeats 1400000

/-- Actual many-electron relative/positive Strong Scott theorem
with the normalized B4 errors derived from the precise cited Ivrii
inner/outer estimates, TF Euler/nonpositive variational energy/mass and chemical-potential
bounds; global Coulomb screening is derived and classical hydrogen profile/tail. The external literature
inputs themselves and the spectral-series existence remain explicit. -/
theorem actual_ground_scott_from_ivrii_tf_energy
    (uH:ℕ→(actualHydrogenHamiltonian 1 (0:X)).domain)(μ:ℕ→ℝ)
    (hμ:∀ j,0≤μ j)
    (heH:∀ j,actualHydrogenHamiltonian 1 0 (uH j)=(-(μ j:ℂ)) • ((uH j):Lp ℂ 2 (volume:Measure X)))
    (d:X→ℝ)(hs:∀ x,HasSum (fun j=>hydrogenEigenDensity (uH j) x) (d x))
    {q c C H T kT:ℝ}(hq:0<q)(hc:0<c)(hC:0<C)(hH:0≤H)(hkT:0<kT)
    (hd:∀ x,c*(1+‖x‖)^(-(3:ℝ)/2)≤d x ∧ d x≤C*(1+‖x‖)^(-(3:ℝ)/2))
    (hdm:Measurable d)(tail:HydrogenTailInput d H T):
    ∃ c₀ C₀ B₀:ℝ,0<c₀ ∧ 0<C₀ ∧ 0<B₀ ∧ ∀ {k n s M:ℕ}
      (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
      (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(α:Fin M→ℝ),
      (∀ j,q≤α j)→(∀ j,α j≤1)→(∑ j,α j)≤1→
      ∀ {Z ε κ δ A B:ℝ},1≤Z→0<ε→κ≤(1:ℝ)/100→0≤δ→0<A→0≤B→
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
      ∀ (tf:X→ℝ)(ν:ℝ),Measurable tf→
      (∀ y,0≤tf y)→Integrable tf→MemLp tf (ENNReal.ofReal (5/3:ℝ)) volume→
      (∫ y,tf y)≤Z→
      kT*(∫ y,tf y^((5:ℝ)/3))+tfHartreeEnergy tf-(∑ j,α j*Z*tfScreen tf (R j))≤0→
      tfScreenBudgetConst kT≤B→|ν|≤B*Z^((4:ℝ)/3)→
      (∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf ν y))→
      let rho:=groundContinuousDensity e idx R charges v
      let model:=fun j=>hydrogenPhysicalModel d (charges j) (R j)
      IvriiInnerCorollaryInput rho model R Z κ δ A→
      IvriiOuterFirstBranchInput rho tf R Z δ A→
      let D:=max (ivriiInnerAdapterCoeff A) (ivriiOuterAdapterCoeff A B H)
      let Q:=comparisonCoeff ((physicalHolderCoeff 2 (by norm_num)*rawMassUniformCoeff B₀ D+C₀)/c₀) (D/c₀)*Z^(-finalExponent ε)
      ∀ m p,dist p (R m)≤coreRadius Z ε→
        |rho p/model m p-1|≤Q ∧ (Q<1→0<rho p):=by
  obtain ⟨c₀,C₀,B₀,hc₀,hC₀,hB₀,hTheo⟩:=actual_ground_scott_from_ivrii uH μ hμ heH d hs hq hc hC hH hd hdm tail
  refine ⟨c₀,C₀,B₀,hc₀,hC₀,hB₀,?_⟩
  intro k n s M e idx R α ha ha1 hTot Z ε κ δ A B hZ hε hκ hδ hA hB E
  dsimp only
  intro hE v he hLarge hLargeInner hTailLarge hSepCore hSep tf ν hTF hn hI hLp hMass hEnergy hBS hν hEuler inner outer
  have hScreen:∀ y,|tfScreen tf y|≤B*Z^((4:ℝ)/3):=by
    intro y
    exact (tf_screen_from_energy R α tf hn hTF hI hLp (zero_lt_one.trans_le hZ) hkT
      (fun j=>hq.le.trans (ha j)) hTot hMass hEnergy y).trans
        (mul_le_mul_of_nonneg_right hBS (Real.rpow_nonneg (zero_le_one.trans hZ) _))
  exact hTheo e idx R α ha ha1 hTot hZ hε hκ hδ hA hB E hE v he
    hLarge hLargeInner hTailLarge hSepCore hSep tf ν hTF hScreen hν hEuler inner outer

end
end ScottKinetic
#print axioms ScottKinetic.actual_ground_scott_from_ivrii_tf_energy
