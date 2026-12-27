import ScottHydrogenRawModelBridge

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators InnerProductSpace LinearPMap
local notation "X" => Space 3
set_option maxHeartbeats 1200000

/-- Actual many-electron relative/positive Strong Scott comparison
with the physical charge-scaled hydrogen model. All model center,
mass and Holder data have been removed from the input: only the
classical hydrogen series and its two-sided profile, and the original
B4 raw inner/outer comparison errors, remain as external analytic
inputs. The constants are chosen before molecular geometry/charges,
particle counts or eigenvector. -/
theorem actual_ground_scott_hydrogen_relative_positive
    (uH:ℕ→(actualHydrogenHamiltonian 1 (0:X)).domain)(μ:ℕ→ℝ)
    (hμ:∀ j,0≤μ j)
    (heH:∀ j,actualHydrogenHamiltonian 1 0 (uH j)=(-(μ j:ℂ)) • ((uH j):Lp ℂ 2 (volume:Measure X)))
    (d:X→ℝ)(hs:∀ x,HasSum (fun j=>hydrogenEigenDensity (uH j) x) (d x))
    {q c C:ℝ}(hq:0<q)(hc:0<c)(hC:0<C)
    (hd:∀ x,c*(1+‖x‖)^(-(3:ℝ)/2)≤d x ∧ d x≤C*(1+‖x‖)^(-(3:ℝ)/2)):
    ∃ c₀ C₀ B₀:ℝ,0<c₀ ∧ 0<C₀ ∧ 0<B₀ ∧ ∀ {k n s M:ℕ}
      (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
      (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→X)(α:Fin M→ℝ),
      (∀ j,q≤α j)→(∀ j,α j≤1)→(∑ j,α j)≤1→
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
      64≤Z^((1:ℝ)/20)→(∀ i j,i≠j→2*coreRadius Z ε≤dist (R i) (R j))→
      let rho:=groundContinuousDensity e idx R charges v
      let model:=fun j=>hydrogenPhysicalModel d (charges j) (R j)
      RawScottB4Only rho model R Z ε κ δ A→
      let Q:=comparisonCoeff ((physicalHolderCoeff 2 (by norm_num)*rawMassUniformCoeff B₀ A+C₀)/c₀) (A/c₀)*Z^(-finalExponent ε)
      ∀ m p,dist p (R m)≤ coreRadius Z ε→
        |rho p/model m p-1|≤Q ∧ (Q<1→0<rho p):=by
  obtain ⟨c₀,C₀,B₀,hc₀,hC₀,hB₀,hModel⟩:=raw_scott_model_inputs_from_hydrogen uH μ hμ heH d hs hq hc hC hd
  refine ⟨c₀,C₀,B₀,hc₀,hC₀,hB₀,?_⟩
  intro k n s M e idx R α hα hα1 hSum Z ε κ δ A hZ hε hκ hδ hA E
  dsimp only
  intro hE v he hLarge hSep
  intro raw
  intro m p hp
  let charges:=fun j=>α j*Z
  let rho:=groundContinuousDensity e idx R charges v
  let model:=fun j=>hydrogenPhysicalModel d (charges j) (R j)
  have hz:0<Z:=zero_lt_one.trans_le hZ
  have hCharges:∀ j,0≤charges j:=fun j=>mul_nonneg (hq.le.trans (hα j)) hz.le
  have hTotal:(∑ j,charges j)≤Z:=by
    simp_rw [charges]
    rw [←Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hSum hz.le).trans (by simp)
  have data:=hModel R α hα hα1 rho hZ raw
  constructor
  · exact actual_ground_growing_core_relative_separated e idx R charges hCharges model hZ hε hκ hδ hc₀ hB₀ hA hC₀ hTotal E hE v he hLarge hSep data m p hp
  · intro hsmall
    exact actual_ground_growing_core_positive_separated e idx R charges hCharges model hZ hε hκ hδ hc₀ hB₀ hA hC₀ hTotal E hE v he hLarge hSep data hsmall m p hp

end
end ScottKinetic
#print axioms ScottKinetic.actual_ground_scott_hydrogen_relative_positive
