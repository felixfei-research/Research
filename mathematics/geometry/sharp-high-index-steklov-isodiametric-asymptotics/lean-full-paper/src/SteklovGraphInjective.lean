import SteklovActualWeakGraph

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology ContDiff
namespace SharpSteklov
set_option maxHeartbeats 2000000

instance (K : DiameterAlignedBody) : IsLocallyFiniteMeasure (steklovInteriorVolume K) :=
  inferInstanceAs (IsLocallyFiniteMeasure ((volume : Measure Plane).restrict (interior K.carrier)))

theorem steklov_bulk_distribution_unique (K : DiameterAlignedBody) (v : SteklovBulkL2 K)
    (h : ∀ φ : Plane→ℝ, ∀ hφ : ContDiff ℝ ∞ φ, HasCompactSupport φ →
      tsupport φ⊆interior K.carrier → steklovBulkPair K φ hφ.continuous v=0) :
    v=0 := by
  have hloc : LocallyIntegrableOn (fun z=>v z) (interior K.carrier) (steklovInteriorVolume K) :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have H := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun φ hφ hC hD=>by
      have hh:=h φ hφ hC hD
      rw [steklov_bulk_pair_integral] at hh
      simpa [smul_eq_mul] using hh)
  have hI : ∀ᵐ z ∂steklovInteriorVolume K,z∈interior K.carrier :=
    ae_restrict_mem isOpen_interior.measurableSet
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [H,hI] with z hz hi
  exact hz hi

theorem steklov_graph_mass_injective_zero (K : DiameterAlignedBody) (u : steklovH1 K)
    (h : steklovMassMap K u.val=0) : u=0 := by
  have H (i : Fin 2) : steklovDerivMap K i u.val=0 := by
    apply steklov_bulk_distribution_unique K
    intro φ hφ hC hD
    have hh:=steklov_graph_weak K u i φ (hφ.of_le (by norm_num)) hC hD
    rw [h] at hh
    simpa [steklovBulkPair] using hh
  have hx : steklovDxMap K u.val=0 := H 0
  have hy : steklovDyMap K u.val=0 := H 1
  obtain ⟨A,B,hA,hB,hTrace⟩:=steklov_H1_trace_estimate K
  have ht:=hTrace u (1/2) (by norm_num) le_rfl
  rw [h,hx,hy] at ht
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,mul_zero,add_zero] at ht
  have hT : steklovTraceMap K u.val=0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (steklovTraceMap K u.val)]
  have hN:=steklov_graph_norm_identity K u.val
  rw [h,hx,hy,hT] at hN
  simp at hN
  exact hN

theorem steklov_graph_mass_injective (K : DiameterAlignedBody) :
    Function.Injective (fun u : steklovH1 K=>steklovMassMap K u.val) := by
  intro u v h
  apply sub_eq_zero.mp
  apply steklov_graph_mass_injective_zero K
  change steklovMassMap K (u.val-v.val)=0
  change steklovMassMap K u.val=steklovMassMap K v.val at h
  rw [map_sub,h,sub_self]

#print axioms steklov_bulk_distribution_unique
#print axioms steklov_graph_mass_injective
end SharpSteklov
