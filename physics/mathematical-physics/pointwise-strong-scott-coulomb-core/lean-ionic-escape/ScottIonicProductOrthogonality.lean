import ScottIonicProductStabilizer

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 2000000

theorem realDir_tsupport_subset {m:ℕ}{H:Type*}[NormedAddCommGroup H][NormedSpace ℝ H]
    (f:Space m→H)(j:Space m):tsupport (realDir f j)⊆tsupport f:=by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  exact hx (by simp [realDir,fderiv_of_notMem_tsupport ℝ h])

theorem negLap_zero_outside_support {m:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (f:Space m→H)(x:Space m)(hx:x∉tsupport f):negLap f x=0:=by
  change -(∑ i:Fin m,realDir (realDir f (kineticBasis i)) (kineticBasis i) x)=0
  have h (i:Fin m):realDir (realDir f (kineticBasis i)) (kineticBasis i) x=0:=by
    have hh:x∉tsupport (realDir f (kineticBasis i)):=fun ht=>hx (realDir_tsupport_subset f _ ht)
    simp [realDir,fderiv_of_notMem_tsupport ℝ hh]
  simp [h]

theorem molecular_compact_action_ae {d N:ℕ}
    (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (g:Space (d+3)→SpinSpace N s)(hg:ContDiff ℝ 2 g)(hs:HasCompactSupport g):
    molecularHamiltonian idx R Z (compactFreeDom g hg hs)=ᵐ[volume]
      (fun x=>negLap g x+molecularPotential idx R Z x • g x):=by
  let u:=compactFreeDom g hg hs
  let V:=cartesianTotalPotential (H:=SpinSpace N s) (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (molecularTermCharge Z)
  change actualFreeKinetic u+V u=ᵐ[volume] _
  have hA:=compact_free_map g hg hs
  have hK:=compact_component_ae Finset.univ g hg hs
  have hU:((u:Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))):Space (d+3)→SpinSpace N s)=ᵐ[volume] g:=
    MemLp.coeFn_toLp (hg.continuous.memLp_of_hasCompactSupport hs)
  have hV:=cartesian_total_potential_ae (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (molecularTermCharge Z) u
  filter_upwards [Lp.coeFn_add (actualFreeKinetic u) (V u),hK,hU,hV] with x h1 h2 h3 h4
  rw [h1,Pi.add_apply,show actualFreeKinetic u=compactComponentLp Finset.univ g hg hs from hA,h2]
  change V u x=cartesianTotalWeight (molecularTermTag idx) (molecularTermCenter idx R) (molecularTermCharge Z) x •
    (u:Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))) x at h4
  rw [h4,molecular_total_weight_exact,h3]
  rfl

theorem tagged_product_stabilizer_l2 (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (ha:compactSmoothL2 φ ((contDiff_infty.mp hφ) 0) hφS∈fermionicSector idx)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f)
    (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0):
    let w:=compactSmoothL2 (taggedProductField e t φ f) ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 0)
      (tagged_product_compact e t φ hφS f hfS)
    electronExchange (tagProductIndex e idx) σ w=electronSign σ • w:=by
  intro w
  let G:=taggedProductField e t φ f
  let U:=electronCoordinateExchange (tagProductIndex e idx) σ
  have hw:(w:Space ((k+3)+3)→SpinSpace (n+1) s)=ᵐ[volume] G:=MemLp.coeFn_toLp
    ((tagged_product_smooth e t φ hφ f hf).continuous.memLp_of_hasCompactSupport (tagged_product_compact e t φ hφS f hfS))
  apply Lp.ext
  filter_upwards [electron_exchange_ae (tagProductIndex e idx) σ w,Lp.coeFn_smul (electronSign σ) w,
    hw,U.measurePreserving.quasiMeasurePreserving.ae_eq_comp hw] with x h1 h2 h3 h4
  rw [h1,h2,Pi.smul_apply,h3]
  change w (U x)=G (U x) at h4
  rw [h4]
  exact tagged_product_stabilizer_field e idx t φ ((contDiff_infty.mp hφ) 0) hφS ha f σ hσ x

/-- If the tag is exchanged with a different electron, the true product
and the labeled molecular Hamiltonian of the unexchanged product have
disjoint overlap with that exchanged product. This uses locality of the
classical Laplacian on the verified compact smooth graph, not an assumption
that the kinetic term is support-preserving. -/
theorem tagged_product_cross_energy_zero (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f)
    (D:ℝ)(hY:tsupport φ⊆closedBall 0 D)(hX:∀ x,‖x‖≤D→f x=0)
    (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0≠0):
    let w:=compactFreeDom (taggedProductField e t φ f) ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2)
      (tagged_product_compact e t φ hφS f hfS)
    ⟪electronExchange (tagProductIndex e idx) σ (w:Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))),
      molecularHamiltonian (tagProductIndex e idx) R Z w⟫_ℂ=0:=by
  intro w
  let L:=Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
  let G:=taggedProductField e t φ f
  let I:=tagProductIndex e idx
  let U:=electronCoordinateExchange I σ
  have hw:((w:L):Space ((k+3)+3)→SpinSpace (n+1) s)=ᵐ[volume] G:=MemLp.coeFn_toLp
    ((tagged_product_smooth e t φ hφ f hf).continuous.memLp_of_hasCompactSupport (tagged_product_compact e t φ hφS f hfS))
  have hH:=molecular_compact_action_ae I R Z G
    ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 2) (tagged_product_compact e t φ hφS f hfS)
  rw [L2.inner_def,←integral_zero (α:=Space ((k+3)+3)) (μ:=volume) (G:=ℂ)]
  apply integral_congr_ae
  filter_upwards [electron_exchange_ae I σ (w:L),U.measurePreserving.quasiMeasurePreserving.ae_eq_comp hw,hH] with x h1 h2 h3
  rw [h1]
  change (w:L) (U x)=G (U x) at h2
  rw [h2]
  change molecularHamiltonian I R Z w x=negLap G x+molecularPotential I R Z x • G x at h3
  rw [h3]
  by_cases hz:G (U x)=0
  · simp [hz]
  have hr:f (physicalCoordinateSplit e (U x)).2≠0:=fun h=>hz (by simp [G,taggedProductField,h])
  have hOut:D<‖(physicalCoordinateSplit e (U x)).2‖:=lt_of_not_ge (fun h=>hr (hX _ h))
  obtain ⟨j,hj⟩:=Fin.exists_succ_eq.mpr hσ
  have he: (physicalCoordinateSplit e (U x)).2=electronPosition I x j.succ:=by
    change (physicalCoordinateSplit e (electronCoordinateExchange I σ x)).2=_
    rw [←tag_product_position_zero e idx,electron_position_exchange,←hj]
  rw [he] at hOut
  have hbound:‖electronPosition I x j.succ‖≤‖(physicalCoordinateSplit e x).1‖:=by
    change ‖electronPosition (tagProductIndex e idx) x j.succ‖≤_
    rw [tag_product_position_succ];exact ionic_position_norm_le idx _ j
  have hno:(physicalCoordinateSplit e x).1∉tsupport φ:=by
    intro hm
    have hh:‖(physicalCoordinateSplit e x).1‖≤D:=by simpa [mem_closedBall,dist_zero_right] using hY hm
    linarith
  have hφ0:φ (physicalCoordinateSplit e x).1=0:=by
    by_contra hm
    exact hno (subset_tsupport _ hm)
  have hLap:=negLap_zero_outside_support φ _ hno
  have hG0:G x=0:=by simp [G,taggedProductField,hφ0]
  have hL0:negLap G x=0:=by
    change negLap (taggedProductField e t φ f) x=0
    rw [tagged_product_laplacian e t φ ((contDiff_infty.mp hφ) 2) f ((contDiff_infty.mp hf) 2)]
    simp [taggedProductField,hφ0,hLap]
  simp [hG0,hL0]

theorem tagged_product_cross_mass_zero (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)
    (φ:Space (k+3)→SpinSpace n s)(hφ:ContDiff ℝ ∞s φ)(hφS:HasCompactSupport φ)
    (f:Space 3→ℂ)(hf:ContDiff ℝ ∞s f)(hfS:HasCompactSupport f)
    (D:ℝ)(hY:∀ y,φ y≠0→‖y‖≤D)(hX:∀ x,‖x‖≤D→f x=0)
    (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0≠0):
    let w:=compactSmoothL2 (taggedProductField e t φ f) ((contDiff_infty.mp (tagged_product_smooth e t φ hφ f hf)) 0)
      (tagged_product_compact e t φ hφS f hfS)
    ⟪electronExchange (tagProductIndex e idx) σ w,w⟫_ℂ=0:=by
  intro w
  let G:=taggedProductField e t φ f
  let U:=electronCoordinateExchange (tagProductIndex e idx) σ
  have hw:(w:Space ((k+3)+3)→SpinSpace (n+1) s)=ᵐ[volume] G:=MemLp.coeFn_toLp
    ((tagged_product_smooth e t φ hφ f hf).continuous.memLp_of_hasCompactSupport (tagged_product_compact e t φ hφS f hfS))
  rw [L2.inner_def,←integral_zero (α:=Space ((k+3)+3)) (μ:=volume) (G:=ℂ)]
  apply integral_congr_ae
  filter_upwards [electron_exchange_ae (tagProductIndex e idx) σ w,hw,U.measurePreserving.quasiMeasurePreserving.ae_eq_comp hw] with x h1 h2 h3
  rw [h1,h2]
  change w (U x)=G (U x) at h3
  rw [h3]
  rcases tagged_product_disjoint_pointwise e idx t φ f D hY hX σ hσ x with h|h
  · rw [show G x=0 from h,inner_zero_right]
  · rw [show G (U x)=0 from h,map_zero,inner_zero_left]

end
end ScottKinetic
#print axioms ScottKinetic.negLap_zero_outside_support
#print axioms ScottKinetic.molecular_compact_action_ae
#print axioms ScottKinetic.tagged_product_stabilizer_l2
#print axioms ScottKinetic.tagged_product_cross_energy_zero

#print axioms ScottKinetic.tagged_product_cross_mass_zero
