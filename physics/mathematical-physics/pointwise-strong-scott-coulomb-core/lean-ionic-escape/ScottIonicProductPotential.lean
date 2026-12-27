import ScottIonicProductEnergy

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
set_option maxHeartbeats 2000000

theorem molecular_potential_energy_integral {d N:ℕ}
    (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (f:Space (d+3)→SpinSpace N s)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f):
    let u:=compactFreeDom f hf hs
    let V:=cartesianTotalPotential (molecularTermTag idx) (molecularTermCenter idx R)
      (molecular_term_measurable idx R) (molecularTermCharge Z)
    Integrable (fun x=>molecularPotential idx R Z x*‖f x‖^2) ∧
      (⟪(u:Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))),V u⟫_ℂ).re=
        ∫ x,molecularPotential idx R Z x*‖f x‖^2:=by
  intro u V
  let L:=Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
  have hU:((u:L):Space (d+3)→SpinSpace N s)=ᵐ[volume] f:=MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hs)
  have hV:=cartesian_total_potential_ae (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (molecularTermCharge Z) u
  have hE:(fun x=>(⟪(u:L) x,(V u) x⟫_ℂ).re)=ᵐ[volume]
    (fun x=>molecularPotential idx R Z x*‖f x‖^2):=by
    filter_upwards [hU,hV] with x hu hv
    change V u x=cartesianTotalWeight (molecularTermTag idx) (molecularTermCenter idx R) (molecularTermCharge Z) x • (u:L) x at hv
    rw [hv,molecular_total_weight_exact,hu,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re,pow_two]
  have hI:=Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜:=ℂ) (u:L) (V u))
  refine ⟨hI.congr hE,?_⟩
  rw [L2.inner_def]
  change Complex.reCLM (∫ x,⟪(u:L) x,(V u) x⟫_ℂ)=_
  rw [←Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜:=ℂ) (u:L) (V u))]
  exact integral_congr_ae hE

def remoteNuclear (R:Fin M→Space 3)(Z:Fin M→ℝ)(x:Space 3):ℝ:=
  ∑ a:Fin M,-Z a*(1/‖x-R a‖)

def remoteRepulsion (idx:Fin (k+3)≃Fin n×Fin 3)(y:Space (k+3))(x:Space 3):ℝ:=
  ∑ i:Fin n,1/‖x-electronPosition idx y i‖

theorem tagged_product_potential_split (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(x:Space ((k+3)+3)):
    molecularPotential (tagProductIndex e idx) R Z x =
      molecularPotential idx R Z (physicalCoordinateSplit e x).1+
      remoteNuclear R Z (physicalCoordinateSplit e x).2+
      remoteRepulsion idx (physicalCoordinateSplit e x).1 (physicalCoordinateSplit e x).2:=by
  unfold molecularPotential remoteNuclear remoteRepulsion
  simp only [Fin.sum_univ_succ,tag_product_position_zero,tag_product_position_succ]
  simp only [Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),Fin.succ_inj,if_false,if_true,zero_mul,zero_add]
  change (∑ a:Fin M,-Z a*(1/‖(physicalCoordinateSplit e x).2-R a‖))+
    (∑ i:Fin n,∑ a:Fin M,-Z a*(1/‖electronPosition idx (physicalCoordinateSplit e x).1 i-R a‖))+
    ((∑ j:Fin n,(1:ℝ)/2*(1/‖(physicalCoordinateSplit e x).2-electronPosition idx (physicalCoordinateSplit e x).1 j‖))+
      ∑ i:Fin n,((1:ℝ)/2*(1/‖electronPosition idx (physicalCoordinateSplit e x).1 i-(physicalCoordinateSplit e x).2‖)+
      ∑ j:Fin n,(if i=j then 0 else (1:ℝ)/2)*(1/‖electronPosition idx (physicalCoordinateSplit e x).1 i-electronPosition idx (physicalCoordinateSplit e x).1 j‖)))=_
  rw [Finset.sum_add_distrib]
  simp_rw [norm_sub_rev (electronPosition idx (physicalCoordinateSplit e x).1 _) ((physicalCoordinateSplit e x).2)]
  simp only [←Finset.mul_sum]
  ring

theorem remote_nuclear_nonpositive (R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ a,0≤Z a)(x:Space 3):
    remoteNuclear R Z x≤0:=Finset.sum_nonpos (fun a _=>mul_nonpos_of_nonpos_of_nonneg (by linarith [hZ a]) (by positivity))

theorem remote_repulsion_bound (idx:Fin (k+3)≃Fin n×Fin 3)(y:Space (k+3))(x:Space 3)
    (D Q:ℝ)(hQ:0<Q)(hY:‖y‖≤D)(hX:D+Q<‖x‖):
    remoteRepulsion idx y x≤n/Q:=by
  calc
    _≤∑ i:Fin n,1/Q:=by
      apply Finset.sum_le_sum
      intro i _
      have hpos:‖electronPosition idx y i‖≤D:=(ionic_position_norm_le idx y i).trans hY
      have ht:=norm_sub_le x (x-electronPosition idx y i)
      have hh:=norm_sub_le (x-electronPosition idx y i+electronPosition idx y i) (electronPosition idx y i)
      have htri:‖x‖≤‖x-electronPosition idx y i‖+‖electronPosition idx y i‖:=by
        have h:=norm_add_le (x-electronPosition idx y i) (electronPosition idx y i)
        simpa using h
      exact one_div_le_one_div_of_le hQ (by linarith)
    _=_:=by simp [div_eq_mul_inv]

end
end ScottKinetic
#print axioms ScottKinetic.molecular_potential_energy_integral
#print axioms ScottKinetic.tagged_product_potential_split
#print axioms ScottKinetic.remote_repulsion_bound
