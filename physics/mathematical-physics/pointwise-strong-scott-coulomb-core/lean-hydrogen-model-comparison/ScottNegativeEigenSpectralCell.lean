import ScottNegativeEigenForceData

namespace ScottKinetic
noncomputable section
open ScottFourier ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H:=InnerProductSpace.complexToReal
local notation "X" => Space 3
local notation "L" => Lp H 2 (volume:Measure X)
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1000000
variable {κ:Type*}[Fintype κ]

/-- A true negative-energy eigenstate of a literal attractive
Coulomb multiplier has a local spectral density cell. The bound
does not depend on its eigenvalue, hence applies to excited states. -/
theorem actual_negative_eigen_density_cell (u:(B).domain)(μ:ℝ)(hμ:0≤μ)
    (z:κ→ℝ)(c:κ→X)(hz:∀ j,0≤z j)
    (he:∀ᵐ x ∂(volume:Measure X),B u x+μ • (u:L) x=tagNuclearPotential z c x • (u:L) x)
    (a b:X→ℝ){Da Db C La Lb:ℝ}
    (ha:TagCutoff a Da)(hb:TagCutoff b Db)
    (hC:0≤C)(hLa:0≤La)(hLb:0≤Lb)(hn:NestedDerivativeCutoffs a b)
    (hLaB:∀ x,|tagLaplacian a x|≤La)(hLbB:∀ x,|tagLaplacian b x|≤Lb)
    (hLs:∀ x,x∉ball (0:X) 4→tagLaplacian b x=0)
    (hOne:∀ x∈ball (0:X) 1,b x=1)
    (hCoulomb:(∑ j,z j)≤C ∨ ∀ x∈ball (0:X) 4,|tagNuclearPotential z c x|≤C):
    SpectralDensityCell (E:=H) (fun x=>‖actualTagContinuousRep u x‖^2)
      (max 1 (tagUniformForceCoeff C Da Db Lb)) (tagLocalMass (u:L)):=by
  let U: L:=u
  let O:L:=(μ:ℂ) • U
  let W:L:=0
  have hg:=actual_negative_eigen_force_data u μ hμ (tagNuclearPotential z c) he
  obtain ⟨v,seq,P,Ta,Tb,hv,hP,hGa,hGb,hEq,hMass,hF,hForce⟩:=
    actual_force_graph_local_cutoff U O W z c hz hg a b ha hb hC hLa hLb hn hLaB hLbB hLs hCoulomb
  have hbM:AEStronglyMeasurable b (volume:Measure X):=hb.smooth.continuous.aestronglyMeasurable
  have hbB:∀ᵐ x ∂volume,|b x|≤1:=ae_of_all _ hb.valueBound
  have hO:=bounded_real_weight_memLp b hbM zero_le_one hbB O (Lp.memLp O)
  have hW:=bounded_real_weight_memLp b hbM zero_le_one hbB W (Lp.memLp W)
  have hOeq:(fun x=>b x • O x)=ᵐ[volume] fun x=>μ • (b x • U x):=by
    filter_upwards [Lp.coeFn_smul (μ:ℂ) U] with x hx
    change b x • O x = _
    change O x=(μ:ℂ) • U x at hx
    rw [hx]
    calc
      b x • ((μ:ℂ) • U x)= (μ:ℂ) • (b x • U x):=smul_comm _ _ _
      _=_:=(RCLike.real_smul_eq_coe_smul (K:=ℂ) μ (b x • U x)).symm
  have hApos:=actual_tag_scalar_cross _ Tb _ hGb _ hO hμ hOeq
  have hZero:∀ᵐ x ∂(volume:Measure X),W x=0:=Lp.coeFn_zero H 2 volume
  have hWpos:0≤(∫ x:X,⟪Tb x,b x • W x⟫_ℂ).re:=by
    have he':(fun x:X=>⟪Tb x,b x • W x⟫_ℂ)=ᵐ[volume] fun _=>0:=by
      filter_upwards [hZero] with x hx
      simp [hx]
    rw [integral_congr_ae he',integral_zero,Complex.zero_re]
  have hEnergy:=actual_tagged_l2_force_bound Tb _ _ _ hGb.hT hO hW hF hEq hApos hWpos
  have hM:=tagLocalMass_nonneg U
  exact actual_cutoff_graph_spectral_cell u U rfl b Tb _ hOne hGb
    (hMass.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (tagUniformForceCoeff C Da Db Lb)) hM))
    ((hEnergy.trans hForce).trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hM))

end
end ScottKinetic
#print axioms ScottKinetic.actual_negative_eigen_density_cell
