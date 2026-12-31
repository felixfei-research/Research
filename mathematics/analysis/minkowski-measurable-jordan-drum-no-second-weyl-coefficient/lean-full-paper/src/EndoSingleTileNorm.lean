import EndoTileSmoothExtension
import EndoGlobalNormSummable
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_support_graph_mono {Ω Ξ : Set Plane} (hΩ : MeasurableSet Ω) (hΞ : MeasurableSet Ξ) (h : Ω⊆Ξ) :
    endoSupportGraph Ω≤endoSupportGraph Ξ := by
  intro u hu
  refine ⟨?_,?_⟩
  · apply (endo_restrict_zero_iff Ξ hΞ u.1).mpr
    filter_upwards [(endo_restrict_zero_iff Ω hΩ u.1).mp hu.1] with z hz
    exact fun hZ=>hz (fun h' =>hZ (h h'))
  · apply (Submodule.mem_iInf _).mpr
    intro i
    apply (endo_restrict_zero_iff Ξ hΞ (endoGradComponent i u.2)).mpr
    filter_upwards [(endo_restrict_zero_iff Ω hΩ _).mp ((Submodule.mem_iInf _).mp hu.2 i)] with z hz
    exact fun hZ=>hz (fun h' =>hZ (h h'))

theorem endo_tileOpen_measurable (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) :
    MeasurableSet (tileOpen D q A k) := by rw [tile_open_eq_interior];exact isOpen_interior.measurableSet

theorem endo_other_tile_integral_zero (D : ℝ) (q : ℕ) (A : ℕ→Bool) {k l : TileId q} (hne : k≠l)
    (f : PlaneMass) (hf : ∀ᵐ z ∂(volume : Measure Plane), z∉tileOpen D q A k→f z=0) :
    (∫ z in tileOpen D q A l,(f z)^2)=0 := by
  have H := hf.filter_mono (ae_mono (Measure.restrict_le_self (s:=tileOpen D q A l)))
  apply integral_eq_zero_of_ae
  filter_upwards [H,ae_restrict_mem (endo_tileOpen_measurable D q A l)] with z h hz
  have hh : z∉tileOpen D q A k := fun hk=>Set.disjoint_left.mp (tileOpen_pairwise D q A hne) hk hz
  simp [h hh]

theorem endo_other_tile_pullback_zero (D : ℝ) (q : ℕ) (A : ℕ→Bool) {k l : TileId q} (hne : k≠l)
    (u : GradGraph) (hu : u∈endoSupportGraph (tileOpen D q A k)) :
    endoTilePullback D q A l u=0 := by
  have HM := endo_tile_pullback_mass_identity D q A l u.1
  have hMass := endo_other_tile_integral_zero D q A hne u.1
    ((endo_restrict_zero_iff _ (endo_tileOpen_measurable D q A k) _).mp hu.1)
  rw [hMass] at HM
  have hM : (endoTilePullback D q A l u).fst=0 := by
    change (endoTileScale D q l)^2*‖(endoTilePullback D q A l u).fst‖^2=0 at HM
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp HM).resolve_left (pow_ne_zero _ (endo_tile_scale_pos D q l).ne')))
  have H (i : Fin 2) : (endoTileScale D q l)^2*
      ‖endoAffinePullback (endo_tile_scale_pos D q l) (endoTileX D q A l) (endoTileY D q A l)
        (endoTileWidth A l) 1 (endoGradComponent i u.2)‖^2=0 := by
    rw [endo_tile_pullback_mass_identity]
    exact endo_other_tile_integral_zero D q A hne _ ((endo_restrict_zero_iff _ (endo_tileOpen_measurable D q A k) _).mp
      ((Submodule.mem_iInf _).mp hu.2 i))
  have hG := endo_tile_grad_norm D q A l u.2
  rw [H 0,H 1,add_zero] at hG
  have hG' : (endoTilePullback D q A l u).snd=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hG)
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext hM hG'

theorem endo_single_tile_norms (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q)
    (u : GradGraph) (hu : u∈endoSupportGraph (tileOpen D q A k)) :
    ‖u.1‖^2=(endoTileScale D q k)^2*‖(endoTilePullback D q A k u).fst‖^2 ∧
      ‖u.2‖^2=‖(endoTilePullback D q A k u).snd‖^2 := by
  have hU := endo_support_graph_mono (endo_tileOpen_measurable D q A k) isOpen_interior.measurableSet
    (tileOpen_in_domain D q A k) hu
  rw [endo_global_mass_sum D q A u hU,endo_tile_grad_sq_sum D q A u hU]
  constructor
  · rw [tsum_eq_single k (fun l hne=>by rw [endo_other_tile_pullback_zero D q A hne.symm u hu];simp)]
  · rw [tsum_eq_single k (fun l hne=>by rw [endo_other_tile_pullback_zero D q A hne.symm u hu];simp)]

#print axioms endo_other_tile_pullback_zero
#print axioms endo_single_tile_norms
end EndoConnected
