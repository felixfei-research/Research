import ScottNonoverlapCharacterEnergy

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
set_option maxHeartbeats 2100000

/-- The actual disjoint ionic-orbital product has an actual nonzero
fermionic projection. Its normalized projected molecular energy equals
the labeled product Rayleigh energy, with no penalty from antisymmetry. -/
theorem actual_normalized_ionic_wedge (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (ha:compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS∈fermionicSector idx)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f)
    (D:ℝ)(hY:tsupport φ⊆closedBall 0 D)(hX:∀ x,‖x‖≤D→f x=0)
    (hφN:‖compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS‖=1)
    (hfN:‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfS‖=1):
    let A:=molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z
    ∃ q:A.domain,(q:L)∈fermionicSector (tagProductIndex e idx) ∧ ‖(q:L)‖=1 ∧
      (⟪(q:L),A q⟫_ℂ).re=
      molecularExpectation (tagProductIndex e idx) R Z (taggedProductField e t φ f)
        ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2) (tagged_product_compact e t φ hφS f hfS):=by
  classical
  intro A
  let I:=tagProductIndex e idx
  let G:=Equiv.Perm (Fin (n+1))
  let S:Finset G:=Finset.univ.filter (fun σ=>σ 0=0)
  have hS:S.Nonempty:=⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let w:A.domain:=compactFreeDom (taggedProductField e t φ f)
    ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2) (tagged_product_compact e t φ hφS f hfS)
  have hw:‖(w:L)‖=1:=by
    have hm:=tagged_product_mass e t φ hφ hφS f hf hfS
    rw [hφN,hfN] at hm
    change ‖(w:L)‖^2=(1:ℝ)^2*(1:ℝ)^2 at hm
    have hh:‖(w:L)‖^2=(1:ℝ)^2:=by norm_num at hm;simpa using hm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hh
  have hfix (σ:G)(hσ:σ∈S):electronExchange I σ (w:L)=electronSign σ • (w:L):=
    tagged_product_stabilizer_l2 e idx t φ hφ hφS ha f hf hfS σ (by simpa [S] using hσ)
  have hmass (σ:G)(hσ:σ∉S):⟪electronExchange I σ (w:L),(w:L)⟫_ℂ=0:=
    tagged_product_cross_mass_zero e idx t φ hφ hφS f hf hfS D
      (fun y hy=>by simpa [Metric.mem_closedBall,dist_zero_right] using hY (subset_tsupport _ hy))
      hX σ (by simpa [S] using hσ)
  have henergy (σ:G)(hσ:σ∉S):⟪electronExchange I σ (w:L),A w⟫_ℂ=0:=
    tagged_product_cross_energy_zero e idx R Z t φ hφ hφS f hf hfS D hY hX σ (by simpa [S] using hσ)
  exact normalized_nonoverlap_character_trial (electronExchange I) electronSign
    (electron_exchange_mul I) electron_sign_mul electron_sign_square electron_sign_real
    A (molecular_hamiltonian_domain_invariant I R Z) (molecular_hamiltonian_exchange I R Z)
    S hS w hw hfix hmass henergy

/-- The actual antisymmetrized normalized ionic-orbital trial attains the
same upper bound as the labeled product, including the true finite
remote interaction. -/
theorem actual_ionic_wedge_upper (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (ha:compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS∈fermionicSector idx)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f)
    (D Q:ℝ)(hQ:0<Q)(hY:tsupport φ⊆closedBall 0 D)(hX:∀ x,‖x‖≤D+Q→f x=0)
    (hφN:‖compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS‖=1)
    (hfN:‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hfS‖=1):
    let A:=molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z
    ∃ q:A.domain,(q:L)∈fermionicSector (tagProductIndex e idx) ∧ ‖(q:L)‖=1 ∧
      (⟪(q:L),A q⟫_ℂ).re≤molecularExpectation idx R Z φ ((contDiff_infty.mp hφ) 2) hφS+
        freeExpectation f ((contDiff_infty.mp hf) 2) hfS+(n:ℝ)/Q:=by
  intro A
  obtain ⟨q,hanti,hn,he⟩:=actual_normalized_ionic_wedge e idx R Z t φ hφ hφS ha f hf hfS D hY
    (fun x hx=>hX x (by linarith)) hφN hfN
  refine ⟨q,hanti,hn,?_⟩
  rw [he]
  exact tagged_product_energy_upper e idx R Z hZ t φ hφ hφS f hf hfS D Q hQ
    (fun y hy=>by simpa [Metric.mem_closedBall,dist_zero_right] using hY (subset_tsupport _ hy))
    hX hφN hfN

end
end ScottKinetic
#print axioms ScottKinetic.actual_normalized_ionic_wedge
#print axioms ScottKinetic.actual_ionic_wedge_upper
