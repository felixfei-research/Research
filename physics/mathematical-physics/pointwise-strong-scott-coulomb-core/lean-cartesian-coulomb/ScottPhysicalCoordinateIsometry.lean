import ScottActualFreeKinetic

namespace ScottKinetic
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
variable {d:ℕ}
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def physicalCoordinateSplit (e:Fin (d+3)≃Fin d⊕Fin 3):
    Space (d+3) ≃ᵐ Space d × Space 3 :=
  (EuclideanSpace.measurableEquiv (Fin (d+3))).trans
    ((MeasurableEquiv.piCongrLeft (fun _:Fin d⊕Fin 3=>ℝ) e).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _:Fin d⊕Fin 3=>ℝ)).trans
        ((EuclideanSpace.measurableEquiv (Fin d)).symm.prodCongr
          (EuclideanSpace.measurableEquiv (Fin 3)).symm)))

theorem physical_coordinate_split_measure (e:Fin (d+3)≃Fin d⊕Fin 3):
    MeasurePreserving (physicalCoordinateSplit e)
      (volume:Measure (Space (d+3))) (volume.prod volume) :=by
  exact ((EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm.prod
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _:Fin d⊕Fin 3=>ℝ)).comp
      ((volume_measurePreserving_piCongrLeft (fun _:Fin d⊕Fin 3=>ℝ) e).comp
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+3)))))

theorem physical_coordinate_split_norm_sq (e:Fin (d+3)≃Fin d⊕Fin 3)(x:Space (d+3)):
    ‖x‖^2=‖(physicalCoordinateSplit e x).1‖^2+‖(physicalCoordinateSplit e x).2‖^2:=by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hL (i:Fin d):((physicalCoordinateSplit e x).1) i=x (e.symm (.inl i)):=by
    simp [physicalCoordinateSplit,MeasurableEquiv.prodCongr,MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,EuclideanSpace.coe_measurableEquiv,EuclideanSpace.coe_measurableEquiv_symm]
  have hR (j:Fin 3):((physicalCoordinateSplit e x).2) j=x (e.symm (.inr j)):=by
    simp [physicalCoordinateSplit,MeasurableEquiv.prodCongr,MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,EuclideanSpace.coe_measurableEquiv,EuclideanSpace.coe_measurableEquiv_symm]
  simp only [hL,hR]
  exact (Fintype.sum_equiv e (fun i=>(x i)^2) (fun i=>(x (e.symm i))^2)
    (fun i=>by change x i ^ 2 = x (e.symm (e i)) ^ 2; rw [e.symm_apply_apply])).trans (Fintype.sum_sum_type _)

theorem measure_equiv_lp_surj {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}(e:X≃ᵐ Y)(he:MeasurePreserving e μ ν):
    Function.Surjective (Lp.compMeasurePreservingₗᵢ (E:=H) (p:=2) ℂ e he):=by
  intro u
  refine ⟨Lp.compMeasurePreserving e.symm he.symm u,?_⟩
  apply Lp.ext
  change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm he.symm u)=ᵐ[μ] u
  have h1:=Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm he.symm u) he
  have h2:=he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u he.symm)
  filter_upwards [h1,h2] with x hx hy
  rw [hx,hy]
  simp [Function.comp_def]

/-- The actual unitary relabeling between arbitrary selected three Cartesian
coordinates and the spectator coordinates, preserving the physical L²
measure and the spin Hilbert value. -/
def physicalCoordinateUnitary (e:Fin (d+3)≃Fin d⊕Fin 3):
    Lp H 2 (volume:Measure (Space (d+3))) ≃ₗᵢ[ℂ]
      Lp H 2 ((volume:Measure (Space d)).prod (volume:Measure (Space 3))) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (physicalCoordinateSplit e).symm
      (physical_coordinate_split_measure e).symm)
    (measure_equiv_lp_surj (physicalCoordinateSplit e).symm (physical_coordinate_split_measure e).symm)

theorem physical_coordinate_unitary_ae (e:Fin (d+3)≃Fin d⊕Fin 3)
    (u:Lp H 2 (volume:Measure (Space (d+3)))):
    physicalCoordinateUnitary e u=ᵐ[(volume:Measure (Space d)).prod volume]
      (fun y=>u ((physicalCoordinateSplit e).symm y)) :=
  Lp.coeFn_compMeasurePreserving u (physical_coordinate_split_measure e).symm

end
end ScottKinetic
#print axioms ScottKinetic.physical_coordinate_split_measure
#print axioms ScottKinetic.physical_coordinate_split_norm_sq
#print axioms ScottKinetic.physical_coordinate_unitary_ae
