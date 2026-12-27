import ScottCurriedTagSmooth

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "T" => Lp F 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "B" => actualFreeKinetic (H:=F) (d:=3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 2000000

theorem component_negLap_smooth_infty (I:Finset (Fin (d+3)))(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f):ContDiff ℝ ∞s (componentNegLap I f):=by
  unfold componentNegLap
  apply ContDiff.neg
  apply ContDiff.sum
  intro i _
  exact compact_dir_smooth_infty _ (compact_dir_smooth_infty f hc _) _

theorem component_negLap_compact (I:Finset (Fin (d+3)))(f:Space (d+3)→H)
    (hs:HasCompactSupport f):HasCompactSupport (componentNegLap I f):=by
  let g:=fun i:Fin (d+3)=>dirDeriv (dirDeriv f (kineticBasis i)) (kineticBasis i)
  have h(J:Finset (Fin (d+3))):HasCompactSupport (∑ i∈J,g i):=by
    classical
    induction J using Finset.induction_on with
    | empty=>rw [Finset.sum_empty];exact HasCompactSupport.zero
    | @insert i J hi IH=>
      rw [Finset.sum_insert hi]
      exact (smooth_dirDeriv_support _ (smooth_dirDeriv_support f hs _) _).add IH
  convert (h I).neg using 1
  funext x
  simp [componentNegLap,g,Finset.sum_apply,Pi.neg_apply]

/-- The actual negative Laplacian of the smooth compact Bochner-valued
tag field agrees with the curried complementary component of the
full classical Cartesian tag Laplacian. -/
theorem compact_curried_tag_negLap (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)(x:Space 3):
    negLap (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs) x=
      compactSpectatorLp e (componentNegLap (selectedTagIndices e) f)
        ((contDiff_infty.mp (component_negLap_smooth_infty _ f hc)) 2)
        (component_negLap_compact _ f hs) x:=by
  let w:=compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs
  let g:=fun j:Fin 3=>dirDeriv (dirDeriv f (kineticBasis (e.symm (.inr j)))) (kineticBasis (e.symm (.inr j)))
  have hg(j:Fin 3):ContDiff ℝ ∞s (g j):=compact_dir_smooth_infty _ (compact_dir_smooth_infty f hc _) _
  have hgs(j:Fin 3):HasCompactSupport (g j):=smooth_dirDeriv_support _ (smooth_dirDeriv_support f hs _) _
  let V:=fun j=>compactSpectatorLp e (g j) ((contDiff_infty.mp (hg j)) 2) (hgs j) x
  have hDD(j:Fin 3):dirDeriv (dirDeriv w (kineticBasis j)) (kineticBasis j) x=V j:=by
    change dirDeriv (dirDeriv (compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs) (kineticBasis j)) (kineticBasis j) x=_
    rw [compact_spectator_dirDeriv e f hc hs,compact_spectator_dirDeriv e (dirDeriv f (tagInjection e (kineticBasis j)))
      (compact_dir_smooth_infty f hc _) (smooth_dirDeriv_support f hs _)]
    simp only [tag_injection_basis]
    rfl
  change -(∑ j:Fin 3,dirDeriv (dirDeriv w (kineticBasis j)) (kineticBasis j) x)=_
  simp_rw [hDD]
  have hG(y:Space d):spectatorSlice e (componentNegLap (selectedTagIndices e) f) x y=-(∑ j:Fin 3,spectatorSlice e (g j) x y):=by
    unfold spectatorSlice componentNegLap selectedTagIndices
    rw [Finset.sum_image]
    intro i _ j _ h
    exact Sum.inr.inj (e.symm.injective h)
  have hm(j:Fin 3):MemLp (spectatorSlice e (g j) x) 2 volume:=
    (spectator_slice_smooth e _ ((contDiff_infty.mp (hg j)) 2) x).continuous.memLp_of_hasCompactSupport
      (spectator_slice_support e _ (hgs j) x)
  have hsum (J:Finset (Fin 3)):((∑ j∈J,V j):F)=ᵐ[volume] (fun y=>∑ j∈J,spectatorSlice e (g j) x y):=by
    classical
    induction J using Finset.induction_on with
    | empty=>simpa using Lp.coeFn_zero H 2 (volume:Measure (Space d))
    | @insert j J hj ih=>
      rw [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (V j) (∑ i∈J,V i),(hm j).coeFn_toLp,ih] with y h1 h2 h3
      rw [h1,Pi.add_apply,h3,Finset.sum_insert hj]
      change (V j) y=_ at h2
      rw [h2]
  let p:=componentNegLap (selectedTagIndices e) f
  have hp:MemLp (spectatorSlice e p x) 2 volume:=
    (spectator_slice_smooth e p ((contDiff_infty.mp (component_negLap_smooth_infty _ f hc)) 2) x).continuous.memLp_of_hasCompactSupport
      (spectator_slice_support e p (component_negLap_compact _ f hs) x)
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg ((∑ j:Fin 3,V j):F),hsum Finset.univ,hp.coeFn_toLp] with y h1 h2 h3
  change (-(∑ j:Fin 3,V j):F) y=hp.toLp _ y
  rw [h1,Pi.neg_apply,h2,h3,hG]

/-- The true tag negative-Laplacian graph in Bochner L², first on
smooth compact physical fields, not an assumed partial graph. -/
theorem compact_curried_tag_graph (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    let J:=physicalCoordinateUnitary (H:=H) e
    let U:=physicalCurryIsometry (H:=H) e
    (U (J (compactSmoothL2 f ((contDiff_infty.mp hc) 0) hs)),
      U (J (compactComponentLp (selectedTagIndices e) f ((contDiff_infty.mp hc) 2) hs)))∈(B).graph:=by
  intro J U
  let g:=compactSpectatorLp e f ((contDiff_infty.mp hc) 2) hs
  have hg:=compact_spectator_contDiff_two e f hc hs
  have hgs:=compact_spectator_lp_hasCompactSupport e f ((contDiff_infty.mp hc) 2) hs
  let v:=compactFreeDom g hg hgs
  refine (B).mem_graph_iff.mpr ⟨v,?_,?_⟩
  · apply Lp.ext
    exact (MemLp.coeFn_toLp (hg.continuous.memLp_of_hasCompactSupport hgs)).trans
      (physical_curry_compact_field_ae e f ((contDiff_infty.mp hc) 2) hs).symm
  · rw [compact_free_map]
    let p:=componentNegLap (selectedTagIndices e) f
    have hp:=component_negLap_smooth_infty (selectedTagIndices e) f hc
    have hps:=component_negLap_compact (selectedTagIndices e) f hs
    have hP:compactComponentLp (selectedTagIndices e) f ((contDiff_infty.mp hc) 2) hs=
      compactSmoothL2 p ((contDiff_infty.mp hp) 0) hps:=by
        rfl
    rw [hP]
    apply Lp.ext
    have h1:=compact_component_ae Finset.univ g hg hgs
    have h2:=physical_curry_compact_field_ae e p ((contDiff_infty.mp hp) 2) hps
    filter_upwards [h1,h2] with x h1 h2
    change compactComponentLp Finset.univ g hg hgs x=U (J (compactSmoothL2 p ((contDiff_infty.mp hp) 0) hps)) x
    rw [h1,h2]
    exact compact_curried_tag_negLap e f hc hs x

/-- True Bochner tag H² operator graph for every actual full H² vector.
The compact smooth result extends by the exact product-currying
isometry, component graph density, and closedness of the free operator. -/
theorem actual_curried_tag_graph (e:Fin (d+3)≃Fin d⊕Fin 3)(u:(A).domain):
    let J:=physicalCoordinateUnitary (H:=H) e
    let U:=physicalCurryIsometry (H:=H) e
    (U (J (u:L)),U (J (componentOnFull (selectedTagIndices e) u)))∈(B).graph:=by
  intro J U
  let q:=smooth_compact_component_graph_sequence (selectedTagIndices e) u
  let C:=fun n=>U (J (compactSmoothL2 (q.seq n) ((contDiff_infty.mp (q.smooth n)) 0) (q.compact n)))
  let D:=fun n=>U (J (compactComponentLp (selectedTagIndices e) (q.seq n)
    ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)))
  have hC:Tendsto C atTop (𝓝 (U (J (u:L)))):=U.continuous.continuousAt.tendsto.comp
    (J.continuous.continuousAt.tendsto.comp q.strongU)
  have hD:Tendsto D atTop (𝓝 (U (J (componentOnFull (selectedTagIndices e) u)))):=U.continuous.continuousAt.tendsto.comp
    (J.continuous.continuousAt.tendsto.comp q.strongComponent)
  have hB:IsSelfAdjoint (B):=actual_free_kinetic_selfadjoint
  exact hB.isClosed.mem_of_tendsto (hC.prodMk_nhds hD) (Eventually.of_forall
    (fun n=>compact_curried_tag_graph e (q.seq n) (q.smooth n) (q.compact n)))

end
end ScottKinetic
#print axioms ScottKinetic.compact_curried_tag_negLap
#print axioms ScottKinetic.compact_curried_tag_graph
#print axioms ScottKinetic.actual_curried_tag_graph
