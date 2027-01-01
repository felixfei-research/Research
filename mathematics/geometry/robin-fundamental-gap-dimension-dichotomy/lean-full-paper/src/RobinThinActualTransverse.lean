import RobinThinTransverseSmooth
import RobinMultiplierPair
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
theorem thin_actual_transverse_form (k : ℕ) :
    ∃ B C : ℝ,0<B ∧ 0≤C ∧ ∀ (D ε β : ℝ) (hD : 0<D) (hε : 0<ε),
      0≤β→ε*β≤B→∀ u : H1 (thinPhysicalRegion k D ε hD hε),
      (∫ z,thinPressurePotential k D ε β C (z 0)*(H1Mass _ u z)^2 ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier)≤
        (∑ i : Fin (k+2),‖partialMap (thinPhysicalRegion k D ε hD hε).carrier i.succ u.val‖^2)+
        β*‖H1Trace (thinPhysicalCentered k D ε hD hε) u‖^2 := by
  obtain ⟨B,C,hB,hC,H0⟩:=thin_smooth_transverse_form k
  refine ⟨B,C,hB,hC,?_⟩
  intro D ε β hD hε hβ hβB
  let K:=thinPhysicalCentered k D ε hD hε
  let P:=fun z : Point (k+3)=>thinPressurePotential k D ε β C (z 0)
  have hP : Continuous P := (thin_pressure_potential_continuous k hD ε β C).comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous
  obtain ⟨M,hM⟩:=(K.region.compactClosure.image hP).isBounded.exists_norm_le
  have hBd : ∀ᵐ z ∂BulkMeasure K.region.carrier,|P z|≤max M 0 := by
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    exact (hM _ (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _)
  let T:=robinMulCLM (BulkMeasure K.region.carrier) P hP.aestronglyMeasurable (max M 0) (le_max_right _ _) hBd
  let A:=fun u : H1 K.region=>⟪H1Mass K.region u,T (H1Mass K.region u)⟫_ℝ
  let Q:=fun u : H1 K.region=>(∑ i : Fin (k+2),‖partialMap K.region.carrier i.succ u.val‖^2)+β*‖H1Trace K u‖^2
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hQ : Continuous Q := by
    unfold Q
    apply Continuous.add _ (continuous_const.mul ((H1Trace K).continuous.norm.pow 2))
    exact continuous_finset_sum _ fun i _=>((((partialMap K.region.carrier i.succ).continuous.comp continuous_subtype_val).norm).pow 2)
  have hEq (u : H1 K.region) : A u=∫ z,P z*(H1Mass K.region u z)^2 ∂BulkMeasure K.region.carrier := by
    unfold A T
    rw [robin_mul_inner]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by ring
  intro u
  change (∫ z,P z*(H1Mass K.region u z)^2 ∂BulkMeasure K.region.carrier)≤Q u
  rw [←hEq]
  obtain ⟨f,hf,hlim⟩:=H1_smooth_dense_sequence K.region u
  apply le_of_tendsto_of_tendsto (hA.continuousAt.tendsto.comp hlim) (hQ.continuousAt.tendsto.comp hlim)
  filter_upwards with n
  have hL : A (H1SmoothValue K.region (f n) (hf n))=∫ z in K.region.carrier,P z*f n z^2 := by
    rw [hEq]
    apply integral_congr_ae
    filter_upwards [H1_smooth_mass_ae K.region (f n) (hf n)] with z hz
    rw [hz]
  change A (H1SmoothValue K.region (f n) (hf n))≤Q (H1SmoothValue K.region (f n) (hf n))
  rw [hL]
  have hR : Q (H1SmoothValue K.region (f n) (hf n))=
      (∑ i : Fin (k+2),∫ z in K.region.carrier,(bulkPartial i.succ (f n) z)^2)+β*(∫ z,f n z^2 ∂surfaceMeasure K) := by
    unfold Q
    rw [smooth_H1_trace_norm_sq K (hf n)]
    simp_rw [smooth_H1_partial_norm_sq K.region (hf n)]
  rw [hR]
  exact H0 D ε β hD hε hβ hβB (f n) (hf n)
#print axioms thin_actual_transverse_form
end RobinFull
