import EndoMixedGlobalForm
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_tile_integral_sq_sum (D : ℝ) (q : ℕ) (A : ℕ→Bool) (f : PlaneMass)
    (hf : ∀ᵐ z ∂(volume : Measure Plane),z∉assembledDomain D q A→f z=0) :
    ‖f‖^2=∑' k : TileId q,(endoTileScale D q k)^2 *
      ‖endoAffinePullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 f‖^2 := by
  simp_rw [endo_tile_pullback_mass_identity]
  rw [endo_Lp_norm_sq]
  have H := integral_add_compl (s:=assembledDomain D q A) isOpen_interior.measurableSet (Lp.memLp f).integrable_sq
  have hZ : (∫ z in (assembledDomain D q A)ᶜ,(f z)^2)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet.compl).mpr hf] with z hz
    simp [hz]
  rw [hZ,add_zero] at H
  rw [←H,endo_tile_measure_sum]
  apply integral_sum_measure
  rw [←endo_tile_measure_sum]
  exact (Lp.memLp f).integrable_sq.integrableOn

theorem endo_grad_component_norm_sq (g : PlaneGrad) :
    ‖g‖^2=‖endoGradComponent 0 g‖^2+‖endoGradComponent 1 g‖^2 := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,endo_Lp_norm_sq,endo_Lp_norm_sq,←integral_add
      (Lp.memLp (endoGradComponent 0 g)).integrable_sq (Lp.memLp (endoGradComponent 1 g)).integrable_sq]
  apply integral_congr_ae
  filter_upwards [(EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).coeFn_compLpL g,
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).coeFn_compLpL g] with z h0 h1
  unfold endoGradComponent
  rw [h0,h1,real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [Real.norm_eq_abs,sq_abs]

theorem endo_tile_grad_norm (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (g : PlaneGrad) :
    ‖endoAffineGradPullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 g‖^2 =
    (endoTileScale D q k)^2*‖endoAffinePullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 (endoGradComponent 0 g)‖^2+
    (endoTileScale D q k)^2*‖endoAffinePullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 (endoGradComponent 1 g)‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  let P (i : Fin 2) := endoAffinePullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 (endoGradComponent i g)
  change ⟪endoTileScale D q k • P 0,endoTileScale D q k • P 0⟫_ℝ+
    ⟪endoTileScale D q k • P 1,endoTileScale D q k • P 1⟫_ℝ=
    (endoTileScale D q k)^2*‖P 0‖^2+(endoTileScale D q k)^2*‖P 1‖^2
  simp only [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (endo_tile_scale_pos D q k)]
  ring

theorem endo_global_mass_sum (D : ℝ) (q : ℕ) (A : ℕ→Bool) (u : GradGraph)
    (hu : u∈endoSupportGraph (assembledDomain D q A)) :
    ‖u.1‖^2=∑' k : TileId q,(endoTileScale D q k)^2*‖(endoTilePullback D q A k u).fst‖^2 := by
  exact endo_tile_integral_sq_sum D q A u.1 ((endo_restrict_zero_iff _ isOpen_interior.measurableSet _).mp hu.1)

theorem endo_tile_grad_sq_sum (D : ℝ) (q : ℕ) (A : ℕ→Bool) (u : GradGraph)
    (hu : u∈endoSupportGraph (assembledDomain D q A)) :
    ‖u.2‖^2=∑' k : TileId q,‖(endoTilePullback D q A k u).snd‖^2 := by
  have hS (i : Fin 2) : ∀ᵐ z ∂(volume : Measure Plane),z∉assembledDomain D q A→endoGradComponent i u.2 z=0 :=
    (endo_restrict_zero_iff _ isOpen_interior.measurableSet _).mp ((Submodule.mem_iInf _).mp hu.2 i)
  have H (i : Fin 2) := endo_tile_integral_sq_sum D q A (endoGradComponent i u.2) (hS i)
  have hsum (i : Fin 2) : Summable (fun k : TileId q=>(endoTileScale D q k)^2*
    ‖endoAffinePullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 (endoGradComponent i u.2)‖^2) := by
    have HI : Integrable (fun z : Plane =>(endoGradComponent i u.2 z)^2)
      ((volume : Measure Plane).restrict (assembledDomain D q A)) := (Lp.memLp _).integrable_sq.integrableOn
    rw [endo_tile_measure_sum] at HI
    simp_rw [endo_tile_pullback_mass_identity]
    exact (hasSum_integral_measure HI).summable
  rw [endo_grad_component_norm_sq,H 0,H 1,←Summable.tsum_add (hsum 0) (hsum 1)]
  apply tsum_congr
  intro k
  exact (endo_tile_grad_norm D q A k u.2).symm

#print axioms endo_global_mass_sum
#print axioms endo_tile_grad_sq_sum
end EndoConnected
