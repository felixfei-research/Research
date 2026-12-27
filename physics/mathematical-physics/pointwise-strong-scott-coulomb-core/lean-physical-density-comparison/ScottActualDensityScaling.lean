import ScottNestedFixedTagCutoffs

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space d))
set_option maxHeartbeats 1200000

def spectatorDensityCenter (idx:Fin d≃Fin n×Fin 3)(b:Space 3):Space d:=
  WithLp.toLp 2 (fun j=>b (idx j).2)

/-- The affine molecular change splits exactly into the spectator
and tagged affine coordinates, with the common physical center. -/
theorem affine_tag_product_split (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)
    (a:ℝ)(b:Space 3)(y:Space d)(x:Space 3):
    affineCoordinate a (commonMolecularCenter (tagProductIndex e idx) b) (sliceEmbed e y x)=
      sliceEmbed e (affineCoordinate a (spectatorDensityCenter idx b) y) (affineCoordinate a b x):=by
  apply (physicalCoordinateSplit e).injective
  have h:physicalCoordinateSplit e
      (sliceEmbed e (affineCoordinate a (spectatorDensityCenter idx b) y) (affineCoordinate a b x))=
      (affineCoordinate a (spectatorDensityCenter idx b) y,affineCoordinate a b x):=
    (physicalCoordinateSplit e).apply_symm_apply _
  rw [h]
  apply Prod.ext
  · ext j
    rw [split_left_apply]
    obtain ⟨⟨l,r⟩,rfl⟩:=idx.symm.surjective j
    change a*(sliceEmbed e y x (e.symm (.inl (idx.symm (l,r))))-
      b (tagProductIndex e idx (e.symm (.inl (idx.symm (l,r))))).2)=
      a*(y (idx.symm (l,r))-b (idx (idx.symm (l,r))).2)
    rw [slice_embed_coord,e.apply_symm_apply,←tag_product_index_succ e idx l r,Equiv.apply_symm_apply,idx.apply_symm_apply]
    rfl
  · ext j
    rw [split_right_apply]
    change a*(sliceEmbed e y x (e.symm (.inr j))-b (tagProductIndex e idx (e.symm (.inr j))).2)=a*(x j-b j)
    rw [slice_embed_coord,e.apply_symm_apply,←tag_product_index_zero e idx j,Equiv.apply_symm_apply]
    rfl

/-- The literal one-particle spin-summed tagged density of the
physical product representation; for antisymmetric states the
single tagged particle is multiplied by the electron count. -/
def physicalTaggedDensity (e:Fin (d+3)≃Fin d⊕Fin 3)(u:L)(x:Space 3):ℝ:=
  (n+1:ℝ)*∫ y:Space d,‖physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e u (y,x)‖^2

/-- Exact physical product representation of the affine molecular
unitary. The square-root Jacobian is that of the entire physical
configuration space. -/
theorem affine_physical_product_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)
    {a:ℝ}(ha:0<a)(b:Space 3)(u:L):
    let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e u
    let V:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
      (affineL2Unitary ha (commonMolecularCenter (tagProductIndex e idx) b) u)
    ∀ᵐ z ∂(volume:Measure (Space d)).prod (volume:Measure (Space 3)),
      V z=(affineAmplitude a (d+3):ℂ) • U
        (affineCoordinate a (spectatorDensityCenter idx b) z.1,affineCoordinate a b z.2):=by
  intro U V
  let p:=commonMolecularCenter (tagProductIndex e idx) b
  let v:=affineL2Unitary ha p u
  have h1:=physical_coordinate_unitary_ae e u
  have h2:=physical_coordinate_unitary_ae e v
  have h3:=affine_unitary_ae ha p u
  have h4:∀ᵐ z ∂(volume:Measure (Space d)).prod (volume:Measure (Space 3)),
      v (sliceEmbed e z.1 z.2)=(affineAmplitude a (d+3):ℂ) • u (affineCoordinate a p (sliceEmbed e z.1 z.2)):=
    (physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae h3
  let T:=fun z:Space d×Space 3=>(affineCoordinate a (spectatorDensityCenter idx b) z.1,affineCoordinate a b z.2)
  have hEq:T=(physicalCoordinateSplit e) ∘ (affineCoordinate a p) ∘ (physicalCoordinateSplit e).symm:=by
    funext z
    change T z=physicalCoordinateSplit e (affineCoordinate a p (sliceEmbed e z.1 z.2))
    rw [affine_tag_product_split e idx a b]
    exact ((physicalCoordinateSplit e).apply_symm_apply _).symm
  have hT:Measure.QuasiMeasurePreserving T ((volume:Measure (Space d)).prod volume) (volume.prod volume):=by
    rw [hEq]
    exact (physical_coordinate_split_measure e).quasiMeasurePreserving.comp
      ((affine_coordinate_quasi ha p).comp (physical_coordinate_split_measure e).symm.quasiMeasurePreserving)
  have h5:=hT.ae_eq_comp h1
  filter_upwards [h2,h4,h5] with z h2 h4 h5
  change V z=v (sliceEmbed e z.1 z.2) at h2
  change U (T z)=u (sliceEmbed e (T z).1 (T z).2) at h5
  rw [h2,h4,affine_tag_product_split e idx a b,←h5]

/-- Exact density scaling. Integration over spectator coordinates cancels
their Jacobian, leaving the physical tagged three-dimensional factor. -/
theorem actual_tag_density_affine (e:Fin (d+3)≃Fin d⊕Fin 3)(idx:Fin d≃Fin n×Fin 3)
    {a:ℝ}(ha:0<a)(b:Space 3)(u:L):
    physicalTaggedDensity e (affineL2Unitary ha (commonMolecularCenter (tagProductIndex e idx) b) u)=ᵐ[volume]
      fun x=>a^3*physicalTaggedDensity e u (affineCoordinate a b x):=by
  let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e u
  let V:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
    (affineL2Unitary ha (commonMolecularCenter (tagProductIndex e idx) b) u)
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space d→Space d×Space 3)
    (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hp:=Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae (affine_physical_product_ae e idx ha b u))
  filter_upwards [hp] with x hx
  change (n+1:ℝ)*(∫ y:Space d,‖V (y,x)‖^2)=a^3*((n+1:ℝ)*∫ y:Space d,‖U (y,affineCoordinate a b x)‖^2)
  have he:(∫ y:Space d,‖V (y,x)‖^2)=
    ∫ y:Space d,a^(d+3)*‖U (affineCoordinate a (spectatorDensityCenter idx b) y,affineCoordinate a b x)‖^2:=by
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    change V (y,x)=(affineAmplitude a (d+3):ℂ) • U (affineCoordinate a (spectatorDensityCenter idx b) y,affineCoordinate a b x) at hy
    rw [hy,norm_smul,mul_pow]
    have hA:‖(affineAmplitude a (d+3):ℂ)‖^2=a^(d+3):=by
      simp [Complex.norm_real,affineAmplitude,Real.sq_sqrt (by positivity : 0≤a^(d+3))]
    rw [hA]
  have hscale:(∫ y:Space d,‖U (affineCoordinate a (spectatorDensityCenter idx b) y,affineCoordinate a b x)‖^2)=
    (a^d)⁻¹*(∫ y:Space d,‖U (y,affineCoordinate a b x)‖^2):=
    affine_integral_scaling (fun y=>‖U (y,affineCoordinate a b x)‖^2) ha (spectatorDensityCenter idx b)
  rw [he,integral_const_mul,hscale]
  rw [pow_add]
  have hA:a^d*(a^d)⁻¹=1:=mul_inv_cancel₀ (pow_ne_zero _ ha.ne')
  calc
    _=(n+1:ℝ)*((a^d*(a^d)⁻¹)*a^3*(∫ y:Space d,‖U (y,affineCoordinate a b x)‖^2)):=by ring
    _=_:=by rw [hA,one_mul];ring

end
end ScottKinetic
#print axioms ScottKinetic.affine_tag_product_split
#print axioms ScottKinetic.affine_physical_product_ae
#print axioms ScottKinetic.actual_tag_density_affine
