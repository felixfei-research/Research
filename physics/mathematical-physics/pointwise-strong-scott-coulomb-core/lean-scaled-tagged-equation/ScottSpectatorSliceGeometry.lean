import ScottActualTagPotentials

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
set_option maxHeartbeats 1800000

def spectatorInjectionLinear (e:Fin (d+3)≃Fin d⊕Fin 3):Space d→ₗ[ℝ] Space (d+3) where
  toFun y:=WithLp.toLp 2 (fun i=>Sum.elim (fun j=>y j) (fun _=>0) (e i))
  map_add' x y:=by
    ext i
    simp only [PiLp.toLp_apply,PiLp.add_apply]
    cases e i <;> simp
  map_smul' c x:=by
    ext i
    simp only [PiLp.toLp_apply,PiLp.smul_apply]
    cases e i <;> simp

def spectatorInjection (e:Fin (d+3)≃Fin d⊕Fin 3):Space d→L[ℝ] Space (d+3):=
  (spectatorInjectionLinear e).toContinuousLinearMap

theorem spectator_injection_coord (e:Fin (d+3)≃Fin d⊕Fin 3)(y:Space d)(i:Fin (d+3)):
    spectatorInjection e y i=Sum.elim (fun j=>y j) (fun _=>0) (e i):=rfl

theorem spectator_injection_basis (e:Fin (d+3)≃Fin d⊕Fin 3)(j:Fin d):
    spectatorInjection e (kineticBasis j)=kineticBasis (e.symm (.inl j)):=by
  ext i
  rw [spectator_injection_coord]
  simp only [kineticBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have hi:i=e.symm (.inl j) ↔ e i=.inl j:=by
    constructor
    · intro h;rw [h,e.apply_symm_apply]
    · intro h;rw [←h,e.symm_apply_apply]
  simp only [hi]
  cases e i <;> simp

theorem spectator_embed_affine (e:Fin (d+3)≃Fin d⊕Fin 3)(y:Space d)(x:Space 3):
    sliceEmbed e y x=spectatorInjection e y+sliceEmbed e 0 x:=by
  ext i
  simp only [slice_embed_coord,PiLp.add_apply,spectator_injection_coord]
  cases e i <;> simp

theorem spectator_embed_norm (e:Fin (d+3)≃Fin d⊕Fin 3)(y:Space d)(x:Space 3):‖y‖≤‖sliceEmbed e y x‖:=by
  have h:=physical_coordinate_split_norm_sq e (sliceEmbed e y x)
  rw [show physicalCoordinateSplit e (sliceEmbed e y x)=(y,x) from (physicalCoordinateSplit e).apply_symm_apply _] at h
  exact le_of_not_gt (fun hlt=>by nlinarith [norm_nonneg (sliceEmbed e y x),sq_nonneg ‖x‖])

def spectatorSlice (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(x:Space 3)(y:Space d):H:=
  G (sliceEmbed e y x)

theorem spectator_slice_smooth (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)
    (hG:ContDiff ℝ 2 G)(x:Space 3):ContDiff ℝ 2 (spectatorSlice e G x):=by
  have he:(fun y=>sliceEmbed e y x)=(fun y=>spectatorInjection e y+sliceEmbed e 0 x):=funext (fun y=>spectator_embed_affine e y x)
  show ContDiff ℝ 2 (G ∘ (fun y=>sliceEmbed e y x))
  rw [he]
  exact hG.comp ((spectatorInjection e).contDiff.add contDiff_const)

theorem spectator_slice_support (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)
    (hG:HasCompactSupport G)(x:Space 3):HasCompactSupport (spectatorSlice e G x):=by
  obtain ⟨R,hR⟩:∃ R,tsupport G⊆closedBall 0 R:=hG.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space d) R)
  intro y hy
  have hz:sliceEmbed e y x∈tsupport G:=subset_tsupport _ hy
  have hnorm:‖sliceEmbed e y x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hR hz
  simpa [mem_closedBall,dist_zero_right] using (spectator_embed_norm e y x).trans hnorm

theorem spectator_slice_first (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(hG:ContDiff ℝ 1 G)
    (y:Space d)(x:Space 3)(j:Fin d):
    dirDeriv (spectatorSlice e G x) (kineticBasis j) y=
      dirDeriv G (kineticBasis (e.symm (.inl j))) (sliceEmbed e y x):=by
  let A:=spectatorInjection e
  let c:=sliceEmbed e 0 x
  have he:(fun y=>sliceEmbed e y x)=(fun y=>A y+c):=funext (fun y=>spectator_embed_affine e y x)
  have hd:=((hG.differentiable (by norm_num)) (A y+c)).hasFDerivAt.comp y (A.hasFDerivAt.add_const c)
  unfold dirDeriv spectatorSlice
  change fderiv ℝ (G ∘ (fun y=>sliceEmbed e y x)) y _ = _
  rw [he]
  change fderiv ℝ (G ∘ (fun y=>A y+c)) y _ = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,spectator_injection_basis]
  rw [spectator_embed_affine]


theorem spectator_slice_second (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(hG:ContDiff ℝ 2 G)
    (y:Space d)(x:Space 3)(i j:Fin d):
    dirDeriv (dirDeriv (spectatorSlice e G x) (kineticBasis j)) (kineticBasis i) y=
      dirDeriv (dirDeriv G (kineticBasis (e.symm (.inl j)))) (kineticBasis (e.symm (.inl i))) (sliceEmbed e y x):=by
  have h1:dirDeriv (spectatorSlice e G x) (kineticBasis j)=
      spectatorSlice e (dirDeriv G (kineticBasis (e.symm (.inl j)))) x:=
    funext (fun y=>spectator_slice_first e G (hG.of_le (by norm_num)) y x j)
  rw [h1,spectator_slice_first _ _ (smooth_dirDeriv_contDiff G hG _) y x i]

/-- The actual complementary spectator Laplacian matches the exact
smooth compact physical slice for every tag position. -/
theorem spectator_slice_laplacian (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(hG:ContDiff ℝ 2 G)
    (y:Space d)(x:Space 3):
    negLap (spectatorSlice e G x) y=componentNegLap (spectatorIndices e) G (sliceEmbed e y x):=by
  rw [spectator_indices_exact]
  unfold negLap componentNegLap
  change -(∑ j:Fin d,dirDeriv (dirDeriv (spectatorSlice e G x) (kineticBasis j)) (kineticBasis j) y)=_
  rw [Finset.sum_image]
  · simp_rw [spectator_slice_second e G hG]
  · intro a _ b _ h
    exact Sum.inl.inj (e.symm.injective h)

end
end ScottKinetic
#print axioms ScottKinetic.spectator_slice_smooth
#print axioms ScottKinetic.spectator_slice_support
#print axioms ScottKinetic.spectator_slice_laplacian
