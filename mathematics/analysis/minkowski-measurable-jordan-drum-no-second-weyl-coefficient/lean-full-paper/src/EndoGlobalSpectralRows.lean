import EndoTileCountFinite
import EndoGlobalNormSummable
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def endoLocalTileSpace (D : ℝ) (q : ℕ) (k : TileId q) :=
  endoPhysicalWindowForm (endoTileWidth (printedBlockSignal q) k) 1 (endoTileWindow D q (printedBlockSignal q) k)

-- Rows are genuine continuous linear functionals on the physical (mass,gradient)
-- ambient graph; the proof uses compact local spectral cuts.
theorem endo_tile_spectral_rows (D : ℝ) (q : ℕ) {E : ℝ} (hE : 0≤E) (k : TileId q) :
    ∃ L : Fin (endoTileMixedCount D q E k)→(GradGraph→L[ℝ] ℝ),
      ∀ u : GradGraph,u∈endoMixedGlobalForm D q (printedBlockSignal q)→
      (∀ i,L i u=0)→
      E*(endoTileScale D q k)^2*‖(endoTilePullback D q (printedBlockSignal q) k u).fst‖^2≤
        ‖(endoTilePullback D q (printedBlockSignal q) k u).snd‖^2 ∧
      ((endoTilePullback D q (printedBlockSignal q) k u).fst≠0 →
      E*(endoTileScale D q k)^2*‖(endoTilePullback D q (printedBlockSignal q) k u).fst‖^2<
        ‖(endoTilePullback D q (printedBlockSignal q) k u).snd‖^2) := by
  let A:=printedBlockSignal q
  let a:=endoTileWidth A k
  let W:=endoTileWindow D q A k
  let En:=E*(endoTileScale D q k)^2
  let S:=endoPhysicalWindowForm a 1 W
  have ha : 0<a := endo_tile_width_pos A k
  letI : CompleteSpace S := (endo_physical_window_closed ha (by norm_num) W).completeSpace_coe
  obtain ⟨P⟩:=endo_local_spectral_cut (E:=En) (W:=W) ha (by norm_num : 0<(1:ℝ)) (by dsimp [En];positivity)
    (endo_tile_window_measurable D q A k)
  let J := endoWindowMass a 1 W
  let G := endoWindowGrad a 1 W
  let L : Fin (endoTileMixedCount D q E k)→(GradGraph→L[ℝ] ℝ) :=
    fun i=>(innerSL ℝ (P.eigs.v i).val).comp (endoTilePullback D q A k)
  refine ⟨L,fun u hu hL=>?_⟩
  have hU : endoTilePullback D q A k u∈S := (Submodule.mem_iInf _).mp hu.2 k
  let w : S := ⟨endoTilePullback D q A k u,hU⟩
  have hR : w∈endoResidual P.eigs.v := (endo_residual_mem _ _).mpr hL
  have hN := endo_window_form_norm_identity W w
  have hMass : J w=(endoTilePullback D q A k u).fst := rfl
  have hGrad : G w=(endoTilePullback D q A k u).snd := rfl
  have hEn : 0≤En := by dsimp [En];positivity
  have H (hw : w≠0) : En*‖J w‖^2<‖G w‖^2 := by
    have HH := P.strict w hw hR
    change ‖J w‖^2<(1+En)⁻¹*‖w‖^2 at HH
    have HH' := (lt_inv_mul_iff₀ (by positivity : 0<1+En)).mp HH
    rw [hN] at HH'
    linarith
  change En*‖J w‖^2≤‖G w‖^2 ∧ (_→En*‖J w‖^2<‖G w‖^2)
  constructor
  · by_cases hw:w=0
    · rw [hw,map_zero,map_zero,norm_zero];simp
    · exact (H hw).le
  · intro h
    apply H
    intro hw
    apply h
    rw [←hMass,hw,map_zero]

theorem endo_global_spectral_rows {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    ∃ (S : Finset (TileId q)) (L : (k : TileId q)→Fin (endoTileMixedCount D q E k)→(GradGraph→L[ℝ] ℝ)),
      (∀ k,k∉S→endoTileMixedCount D q E k=0) ∧
      ∀ u : GradGraph,u∈endoMixedGlobalForm D q (printedBlockSignal q)→u.1≠0→
      (∀ k∈S,∀ i,L k i u=0)→ E*‖u.1‖^2<‖u.2‖^2 := by
  classical
  let S := (endo_tile_count_finite hd hD q hE).toFinset
  choose L hL using fun k=>endo_tile_spectral_rows D q hE k
  have hS (k : TileId q) (hk:k∉S) : endoTileMixedCount D q E k=0 := by
    by_contra h
    exact hk ((Set.Finite.mem_toFinset _).mpr h)
  refine ⟨S,L,hS,fun u hu huM h=>?_⟩
  let A:=printedBlockSignal q
  have hh (k : TileId q) (i : Fin (endoTileMixedCount D q E k)) : L k i u=0 := by
    by_cases hk:k∈S
    · exact h k hk i
    · have := i.isLt
      have hz := hS k hk
      omega
  let f (k : TileId q) := (endoTileScale D q k)^2*‖(endoTilePullback D q A k u).fst‖^2
  let g (k : TileId q) := ‖(endoTilePullback D q A k u).snd‖^2
  have hf : Summable f := endo_global_tile_mass_summable D q A u.1
  have hg : Summable g := endo_global_tile_grad_summable D q A u
  have hF : ‖u.1‖^2=∑' k,f k := endo_global_mass_sum D q A u hu.1
  have hG : ‖u.2‖^2=∑' k,g k := endo_tile_grad_sq_sum D q A u hu.1
  have HK : ∃ k : TileId q,(endoTilePullback D q A k u).fst≠0 := by
    by_contra! h
    have h0 (k : TileId q) : f k=0 := by simp [f,h k]
    simp_rw [h0,tsum_zero] at hF
    exact huM (norm_eq_zero.mp (sq_eq_zero_iff.mp hF))
  obtain ⟨k,hk⟩:=HK
  have HL : ∀ k,E*f k≤g k := fun k=>by simpa only [f,g,mul_assoc] using (hL k u hu (hh k)).1
  have HS : E*f k<g k := by simpa only [f,g,mul_assoc] using (hL k u hu (hh k)).2 hk
  rw [hF,hG,←tsum_mul_left]
  exact (hf.mul_left E).tsum_lt_tsum HL HS hg

#print axioms endo_tile_spectral_rows
#print axioms endo_global_spectral_rows
end EndoConnected
