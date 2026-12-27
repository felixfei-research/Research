import ScottActualCurriedL2

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H:=InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1700000

theorem actual_compact_smooth_l2_sequence (u:L):
    ∃ f:ℕ→Space (d+3)→H,∃ hc:∀ n,ContDiff ℝ ∞s (f n),∃ hs:∀ n,HasCompactSupport (f n),
      Tendsto (fun n=>compactSmoothL2 (f n) ((contDiff_infty.mp (hc n)) 0) (hs n)) atTop (𝓝 u):=by
  let S:Set L:={z|∃ f:Space (d+3)→H,∃ hc:ContDiff ℝ ∞s f,∃ hs:HasCompactSupport f,
    z=compactSmoothL2 f ((contDiff_infty.mp hc) 0) hs}
  have hA:IsSelfAdjoint (A):=actual_free_kinetic_selfadjoint
  have hsub:((A).domain:Set L)⊆closure S:=by
    intro v hv
    let q:=smooth_compact_component_graph_sequence Finset.univ (⟨v,hv⟩:(A).domain)
    exact mem_closure_iff_seq_limit.mpr ⟨_,fun n=>⟨q.seq n,q.smooth n,q.compact n,rfl⟩,q.strongU⟩
  have hd:closure S=univ:=by
    apply eq_univ_of_univ_subset
    have hh:=closure_mono hsub
    rw [closure_closure,hA.dense_domain.closure_eq] at hh
    exact hh
  have hu:u∈closure S:=by rw [hd];trivial
  obtain ⟨v,hv,hlim⟩:=mem_closure_iff_seq_limit.mp hu
  choose f hc hs hEq using hv
  exact ⟨f,hc,hs,hlim.congr hEq⟩

/-- The actual product L² field yields an almost everywhere strongly
measurable spectator-Hilbert-valued field of the tag coordinate. This
uses compact smooth physical L² approximation and the actual Fubini
subsequence theorem. -/
theorem physical_product_curry_aestronglyMeasurable (e:Fin (d+3)≃Fin d⊕Fin 3)(U:P):
    AEStronglyMeasurable (productFiberLp U) (volume:Measure (Space 3)):=by
  let J:=physicalCoordinateUnitary (H:=H) e
  obtain ⟨f,hc,hs,hf⟩:=actual_compact_smooth_l2_sequence (J.symm U)
  let C:=fun n=>J (compactSmoothL2 (f n) ((contDiff_infty.mp (hc n)) 0) (hs n))
  have hC:Tendsto C atTop (𝓝 U):=by
    have h:=J.continuous.continuousAt.tendsto.comp hf
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  obtain ⟨σ,hσ,hconv⟩:=actual_product_fiber_subsequence U U C C hC hC
  have hRaw(n:ℕ):C n=ᵐ[(volume:Measure (Space d)).prod volume]
    (fun z=>spectatorSlice e (f n) z.2 z.1):=
    physical_compact_slice_ae e _ ((contDiff_infty.mp (hc n)) 2) (hs n)
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space d→Space d×Space 3) (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hSlice:∀ᵐ x ∂(volume:Measure (Space 3)),∀ n,∀ᵐ y ∂(volume:Measure (Space d)),
    C n (y,x)=spectatorSlice e (f n) x y:=ae_all_iff.mpr
      (fun n=>Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae_eq_comp (hRaw n)))
  let q:=fun n=>compactSpectatorLp e (f (σ n)) ((contDiff_infty.mp (hc (σ n))) 2) (hs (σ n))
  apply aestronglyMeasurable_of_tendsto_ae atTop (f:=q)
  · intro n
    exact (compact_spectator_lp_continuous _ _ _ _).aestronglyMeasurable
  · filter_upwards [actual_product_memLp_slice U,hconv,hSlice] with x hu hcv hsl
    let g:=fun n=>spectatorSlice e (f (σ n)) x
    have hm(n:ℕ):MemLp (g n) 2 volume:=
      (spectator_slice_smooth e _ ((contDiff_infty.mp (hc (σ n))) 2) x).continuous.memLp_of_hasCompactSupport
        (spectator_slice_support e _ (hs (σ n)) x)
    have hError:Tendsto (fun n=>∫ y,‖g n y-U (y,x)‖^2) atTop (𝓝 0):=by
      apply hcv.1.congr
      intro n
      apply integral_congr_ae
      filter_upwards [hsl (σ n)] with y hy
      rw [hy]
    rw [product_fiber_eq_toLp U x hu]
    exact ScottFourier.actual_real_l2_convergence (fun y=>U (y,x)) g hu hm hError

/-- Actual currying maps product L² into the Bochner L² space with exact
norm-squared equality by Fubini. -/
theorem physical_product_curry_memLp (e:Fin (d+3)≃Fin d⊕Fin 3)(U:P):
    MemLp (productFiberLp U) 2 (volume:Measure (Space 3)):=by
  apply (memLp_two_iff_integrable_sq_norm (physical_product_curry_aestronglyMeasurable e U)).mpr
  exact ((Lp.memLp U).norm.integrable_sq.integral_prod_right).congr ((product_fiber_norm_sq U).mono (fun x h=>h.symm))

def physicalCurryLp (e:Fin (d+3)≃Fin d⊕Fin 3)(U:P):Lp F 2 (volume:Measure (Space 3)):=
  (physical_product_curry_memLp e U).toLp _

theorem physical_curry_norm_sq (e:Fin (d+3)≃Fin d⊕Fin 3)(U:P):‖physicalCurryLp e U‖^2=‖U‖^2:=by
  unfold physicalCurryLp
  rw [l2_norm_sq_physical]
  calc
    _=∫ x,∫ y,‖U (y,x)‖^2:=integral_congr_ae (product_fiber_norm_sq U)
    _=∫ z,‖U z‖^2:= (integral_prod_symm _ (Lp.memLp U).norm.integrable_sq).symm
    _=‖U‖^2:=by simpa using (ScottFourier.real_l2_norm_sq_physical (U:Space d×Space 3→H) (Lp.memLp U)).symm

end
end ScottKinetic
#print axioms ScottKinetic.actual_compact_smooth_l2_sequence
#print axioms ScottKinetic.physical_product_curry_aestronglyMeasurable
#print axioms ScottKinetic.physical_product_curry_memLp
#print axioms ScottKinetic.physical_curry_norm_sq
