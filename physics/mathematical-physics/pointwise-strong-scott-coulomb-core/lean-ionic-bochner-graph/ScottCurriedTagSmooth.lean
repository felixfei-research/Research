import ScottCurriedTagDerivative

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1700000

def tagCoordinateCLM (i:Fin 3):Space 3→L[ℝ] ℝ:=
  PiLp.proj 2 (fun _:Fin 3=>ℝ) i

theorem compact_tag_derivative_basis_expansion (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)(x:Space 3):
    compactTagDerivative e f hc hs x=
      ∑ i:Fin 3,(ContinuousLinearMap.smulRightL ℝ (Space 3) F (tagCoordinateCLM i))
        (compactSpectatorLp e (dirDeriv f (tagInjection e (kineticBasis i)))
          ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) (smooth_dirDeriv_support f hs _) x):=by
  let D:=compactTagDerivative e f hc hs x
  apply ContinuousLinearMap.ext
  intro z
  change D z= _
  simp only [ContinuousLinearMap.sum_apply]
  change D z=∑ i:Fin 3,z i • D (kineticBasis i)
  have hz:∑ i:Fin 3,z i • kineticBasis i=z:=by
    simpa only [kineticBasis,EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr z
  calc
    _=D (∑ i:Fin 3,z i • kineticBasis i):=congrArg D hz.symm
    _=_:=by simp only [map_sum,map_smul]

theorem compact_tag_derivative_continuous (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    Continuous (compactTagDerivative e f hc hs):=by
  have he:compactTagDerivative e f hc hs=fun x=>
      ∑ i:Fin 3,(ContinuousLinearMap.smulRightL ℝ (Space 3) F (tagCoordinateCLM i))
        (compactSpectatorLp e (dirDeriv f (tagInjection e (kineticBasis i)))
          ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) (smooth_dirDeriv_support f hs _) x):=
    funext (compact_tag_derivative_basis_expansion e f hc hs)
  rw [he]
  apply continuous_finset_sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (Space 3) F (tagCoordinateCLM i)).continuous.comp
    (compact_spectator_lp_continuous e _ _ _)

theorem compact_spectator_contDiff_one (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    ContDiff ℝ 1 (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs):=by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x=>(compact_spectator_hasFDerivAt e f hc hs x).differentiableAt,?_⟩
  have h:fderiv ℝ (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs)=compactTagDerivative e f hc hs:=
    funext (fun x=>(compact_spectator_hasFDerivAt e f hc hs x).fderiv)
  rw [h]
  exact compact_tag_derivative_continuous e f hc hs

theorem compact_tag_derivative_contDiff_one (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    ContDiff ℝ 1 (compactTagDerivative e f hc hs):=by
  have he:compactTagDerivative e f hc hs=fun x=>
      ∑ i:Fin 3,(ContinuousLinearMap.smulRightL ℝ (Space 3) F (tagCoordinateCLM i))
        (compactSpectatorLp e (dirDeriv f (tagInjection e (kineticBasis i)))
          ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) (smooth_dirDeriv_support f hs _) x):=
    funext (compact_tag_derivative_basis_expansion e f hc hs)
  rw [he]
  apply ContDiff.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (Space 3) F (tagCoordinateCLM i)).contDiff.comp
    (compact_spectator_contDiff_one e _ (compact_dir_smooth_infty f hc _) (smooth_dirDeriv_support f hs _))

/-- The genuine Bochner spectator field of a smooth compact molecular
function is twice continuously differentiable in the tag coordinate. -/
theorem compact_spectator_contDiff_two (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    ContDiff ℝ 2 (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs):=by
  rw [show (2:WithTop ℕ∞)=1+1 from by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨fun x=>(compact_spectator_hasFDerivAt e f hc hs x).differentiableAt,by simp,?_⟩
  have h:fderiv ℝ (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs)=compactTagDerivative e f hc hs:=
    funext (fun x=>(compact_spectator_hasFDerivAt e f hc hs x).fderiv)
  rw [h]
  exact compact_tag_derivative_contDiff_one e f hc hs

theorem compact_spectator_lp_hasCompactSupport (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ 2 f)(hs:HasCompactSupport f):HasCompactSupport (compactSpectatorLp e f hc hs):=by
  obtain ⟨R,hR⟩:∃ R,tsupport f⊆closedBall 0 R:=hs.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space 3) R)
  intro x hx
  by_contra hn
  apply hx
  have h0(y:Space d):spectatorSlice e f x y=0:=by
    by_contra hy
    have h:=hR (subset_tsupport _ hy)
    have h':‖sliceEmbed e y x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using h
    exact hn (by simpa [mem_closedBall,dist_zero_right] using (slice_embed_norm e y x).trans h')
  apply Lp.ext
  have hM:MemLp (spectatorSlice e f x) 2 volume:=
    (spectator_slice_smooth e f hc x).continuous.memLp_of_hasCompactSupport (spectator_slice_support e f hs x)
  change hM.toLp _=ᵐ[volume] (0:F)
  filter_upwards [hM.coeFn_toLp,Lp.coeFn_zero H 2 (volume:Measure (Space d))] with y h1 h2
  rw [h1,h2,h0]
  rfl

theorem compact_spectator_dirDeriv (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)(v:Space 3):
    dirDeriv (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs) v=
      compactSpectatorLp e (dirDeriv f (tagInjection e v))
        ((contDiff_infty.mp (compact_dir_smooth_infty f hc _)) 2) (smooth_dirDeriv_support f hs _):=by
  funext x
  unfold dirDeriv
  rw [(compact_spectator_hasFDerivAt e f hc hs x).fderiv]
  rfl

end
end ScottKinetic
#print axioms ScottKinetic.compact_spectator_contDiff_two
#print axioms ScottKinetic.compact_spectator_lp_hasCompactSupport
#print axioms ScottKinetic.compact_spectator_dirDeriv
