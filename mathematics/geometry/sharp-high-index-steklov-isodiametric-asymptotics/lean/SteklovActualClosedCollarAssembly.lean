import SteklovActualFittedCollarCount
import SteklovActualCellAssembly
import SteklovActualFrontierFinite

/-!
Orthogonal direct sum in pairwise disjoint *closed physical* buffers of a
single normalized convex body. The supports can use different rotated
charts and need only hold on the actual closed body. On its interior
near every point all but at most one summand vanish locally, so the real
directional derivative energy and genuine arclength trace both add.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators NNReal ENNReal
namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)
variable {ι : Type*} [Fintype ι]

theorem actual_body_boundary_square_integrable_of_global_lip {u : Plane → ℝ} {L : ℝ≥0}
    (hU : LipschitzWith L u) :
    IntegrableOn (fun z => (u z)^2) (frontier K.carrier) (Measure.hausdorffMeasure 1) := by
  let μ := (Measure.hausdorffMeasure (X := Plane) 1).restrict (frontier K.carrier)
  letI : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact K.actual_frontier_hausdorff_measure_finite⟩
  have hSub : frontier K.carrier ⊆ K.carrier := by
    intro z hz
    have H := frontier_subset_closure hz
    rwa [K.compact.isClosed.closure_eq] at H
  have hF := K.compact.of_isClosed_subset isClosed_frontier hSub
  have hCont : Continuous (fun z => (u z)^2) := hU.continuous.pow 2
  obtain ⟨M,hM⟩ := (hF.image hCont).isBounded.exists_norm_le
  apply Integrable.of_bound hCont.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with z hz
  exact hM _ (mem_image_of_mem _ hz)

private theorem closedCollar_isolate_value (S : ι → Set Plane) (v : ι → Plane → ℝ)
    (hD : Pairwise fun i j => Disjoint (S i) (S j))
    (hV : ∀ i z, z ∈ K.carrier → z ∉ S i → v i z=0)
    {z : Plane} (hz : z ∈ K.carrier) (i : ι) (hi : z ∈ S i) :
    K.actualCellProbeSum v z = v i z := by
  classical
  unfold actualCellProbeSum
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact hV j z hz (Set.disjoint_left.mp (hD hj.symm) hi)
  · simp

private theorem closedCollar_all_sum_square (S : ι → Set Plane) (v : ι → Plane → ℝ)
    (hD : Pairwise fun i j => Disjoint (S i) (S j))
    (hV : ∀ i z, z ∈ K.carrier → z ∉ S i → v i z=0)
    {z : Plane} (hz : z ∈ K.carrier) :
    (K.actualCellProbeSum v z)^2 = ∑ i,(v i z)^2 := by
  classical
  by_cases e : ∃ i, z ∈ S i
  · obtain ⟨i,hi⟩ := e
    rw [K.closedCollar_isolate_value S v hD hV hz i hi,Finset.sum_eq_single i]
    · intro j _ hj
      rw [hV j z hz (Set.disjoint_left.mp (hD hj.symm) hi),zero_pow (by decide : (2:ℕ)≠0)]
    · simp
  · have h0 (i : ι) : v i z=0 := hV i z hz (fun h => e ⟨i,h⟩)
    simp only [actualCellProbeSum,h0,Finset.sum_const_zero,zero_pow (by decide : (2:ℕ)≠0)]

private theorem closedCollar_sum_directional_square (S : ι → Set Plane) (v : ι → Plane → ℝ)
    (hS : ∀ i, IsClosed (S i)) (hD : Pairwise fun i j => Disjoint (S i) (S j))
    (hV : ∀ i z, z ∈ K.carrier → z ∉ S i → v i z=0)
    {z : Plane} (hz : z ∈ interior K.carrier) (d : Plane) :
    (lineDeriv ℝ (K.actualCellProbeSum v) z d)^2 = ∑ i,(lineDeriv ℝ (v i) z d)^2 := by
  classical
  have hZero (i : ι) (hi : z ∉ S i) : v i =ᶠ[𝓝 z] (fun _ => 0) := by
    have hNear : ∀ᶠ p in 𝓝 z,p ∈ (S i)ᶜ := (hS i).isOpen_compl.mem_nhds hi
    have hBody : ∀ᶠ p in 𝓝 z,p ∈ interior K.carrier := isOpen_interior.mem_nhds hz
    filter_upwards [hNear,hBody] with p hp hC
    exact hV i p (interior_subset hC) hp
  have hD0 (i : ι) (hi : z ∉ S i) : lineDeriv ℝ (v i) z d = 0 := by
    rw [(hZero i hi).lineDeriv_eq]
    simp [lineDeriv]
  by_cases e : ∃ i, z ∈ S i
  · obtain ⟨i,hi⟩ := e
    have hOther (j : ι) : ∀ᶠ p in 𝓝 z, j ≠ i → v j p=0 := by
      by_cases hji : j=i
      · exact Filter.Eventually.of_forall fun _ h => (h hji).elim
      · exact (hZero j (Set.disjoint_left.mp (hD (show i ≠ j from fun e => hji e.symm)) hi)).mono fun _ hv _ => hv
    have hSame : K.actualCellProbeSum v =ᶠ[𝓝 z] v i := by
      filter_upwards [eventually_all.2 hOther] with p hp
      unfold actualCellProbeSum
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        exact hp j hj
      · simp
    rw [hSame.lineDeriv_eq,Finset.sum_eq_single i]
    · intro j _ hj
      rw [hD0 j (Set.disjoint_left.mp (hD hj.symm) hi),zero_pow (by decide : (2:ℕ)≠0)]
    · simp
  · have hz' (j : ι) : z ∉ S j := fun h => e ⟨j,h⟩
    have hAll : K.actualCellProbeSum v =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [eventually_all.2 (fun j => hZero j (hz' j))] with p hp
      simp only [actualCellProbeSum,hp,Finset.sum_const_zero]
    rw [hAll.lineDeriv_eq]
    have h0 (j : ι) : lineDeriv ℝ (v j) z d=0 := hD0 j (hz' j)
    have hz0 : lineDeriv ℝ (fun _ : Plane => (0 : ℝ)) z d = 0 := by simp [lineDeriv]
    simp only [h0,hz0,Finset.sum_const_zero,zero_pow (by decide : (2:ℕ)≠0)]

theorem actual_closed_collar_sum_forms_add (t : ℝ) (S : ι → Set Plane) (v : ι → Plane → ℝ)
    (hS : ∀ i, IsClosed (S i)) (hD : Pairwise fun i j => Disjoint (S i) (S j))
    (hV : ∀ i z, z ∈ K.carrier → z ∉ S i → v i z=0)
    (hH : ∀ i, EuclideanWeakH1 (interior K.carrier) (v i))
    (hB : ∀ i, IntegrableOn (fun z => (v i z)^2) (frontier K.carrier) (Measure.hausdorffMeasure 1)) :
    K.actualSteklovProbeForm t (K.actualCellProbeSum v) = ∑ i,K.actualSteklovProbeForm t (v i) := by
  classical
  have hBulk : actualEuclideanWeakEnergy (interior K.carrier) (K.actualCellProbeSum v) =
      ∑ i, actualEuclideanWeakEnergy (interior K.carrier) (v i) := by
    let G (i : ι) (z : Plane) :=
      (lineDeriv ℝ (v i) z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))^2+
      (lineDeriv ℝ (v i) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))^2
    have hI (i : ι) : Integrable (G i) (volume.restrict (interior K.carrier)) :=
      ((hH i).2 0).1.integrable_sq.add ((hH i).2 1).1.integrable_sq
    change _ = ∑ i, ∫ z in interior K.carrier, G i z
    rw [← integral_finset_sum Finset.univ (fun i _ => hI i)]
    unfold actualEuclideanWeakEnergy
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    simp only [G]
    rw [K.closedCollar_sum_directional_square S v hS hD hV hz,
      K.closedCollar_sum_directional_square S v hS hD hV hz,Finset.sum_add_distrib]
  have hMass : K.actualBodyBoundaryMass (K.actualCellProbeSum v) =
      ∑ i, K.actualBodyBoundaryMass (v i) := by
    have hSub : frontier K.carrier ⊆ K.carrier := by
      intro z hz
      have H := frontier_subset_closure hz
      rwa [K.compact.isClosed.closure_eq] at H
    unfold actualBodyBoundaryMass
    rw [← integral_finset_sum Finset.univ (fun i _ => hB i)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with z hz
    exact K.closedCollar_all_sum_square S v hD hV (hSub hz)
  unfold actualSteklovProbeForm
  rw [hBulk,hMass,Finset.mul_sum,Finset.sum_sub_distrib]

private theorem single_ae_zero_of_sum_ae_zero (S : ι → Set Plane) (v : ι → Plane → ℝ)
    (hD : Pairwise fun i j => Disjoint (S i) (S j))
    (hV : ∀ i z, z ∈ K.carrier → z ∉ S i → v i z=0)
    (h : K.actualCellProbeSum v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] fun _ => 0) (i : ι) :
    v i =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] fun _ => 0 := by
  filter_upwards [h,ae_restrict_mem isOpen_interior.measurableSet] with z hz hInt
  by_cases hi : z ∈ S i
  · exact (K.closedCollar_isolate_value S v hD hV (interior_subset hInt) i hi).symm.trans hz
  · exact hV i z (interior_subset hInt) hi

theorem actual_closed_disjoint_collar_spaces_assemble (t : ℝ)
    (S : ι → Set Plane) (V : ι → Submodule ℝ (Plane → ℝ))
    (hS : ∀ i, IsClosed (S i)) (hD : Pairwise fun i j => Disjoint (S i) (S j))
    (hFin : ∀ i, FiniteDimensional ℝ (V i))
    (hA : ∀ i u, u ∈ V i → EuclideanWeakH1 (interior K.carrier) u ∧
      (∃ L,LipschitzWith L u) ∧ (∀ z ∈ K.carrier, z ∉ S i → u z=0))
    (hNeg : ∀ i u, u ∈ V i → u ≠ 0 → K.actualSteklovProbeForm t u < 0)
    (hQ : ∀ i u, u ∈ V i → u ≠ 0 →
      ¬ u =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) :
    ∃ W : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = ∑ i,Module.finrank ℝ (V i) ∧
      (∀ u ∈ W, EuclideanWeakH1 (interior K.carrier) u ∧ ∃ L,LipschitzWith L u) ∧
      (∀ u ∈ W, u ≠ 0 → K.actualSteklovProbeForm t u < 0) ∧
      (∀ u ∈ W, u ≠ 0 → ¬ u =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) ∧
      (∀ u ∈ W,∀ z ∈ K.carrier,(∀ i,z ∉ S i) → u z=0) := by
  classical
  letI : ∀ i, FiniteDimensional ℝ (V i) := hFin
  let F := K.actualCellSumLinear V
  have hSup (v : (i : ι) → V i) (i) (z) (hz : z ∈ K.carrier) (hi : z ∉ S i) :
      (v i : Plane → ℝ) z=0 := (hA i (v i) (v i).property).2.2 z hz hi
  have hQsum (v : (i : ι) → V i)
      (h : F v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) :
      v=0 := by
    funext i
    apply Subtype.ext
    by_contra hn
    exact (hQ i (v i) (v i).property hn)
      (K.single_ae_zero_of_sum_ae_zero S (fun j => v j) hD (hSup v) h i)
  have hFi : Function.Injective F := by
    intro v w h
    apply sub_eq_zero.mp
    have h' : F (v-w) = 0 := by rw [map_sub,h,sub_self]
    exact hQsum _ (by rw [h']; exact Filter.Eventually.of_forall fun _ => rfl)
  have hLip (v : (i : ι) → V i) : ∃ L,LipschitzWith L (F v) := by
    choose L hL using fun i => (hA i (v i) (v i).property).2.1
    refine ⟨∑ i,L i,LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (K.actualCellProbeSum (fun i => v i) z) (K.actualCellProbeSum (fun i => v i) w) ≤ _
    simp only [actualCellProbeSum,Real.dist_eq,← Finset.sum_sub_distrib,← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i,(L i : ℝ)*dist z w := Finset.sum_le_sum fun i _ => by
        simpa only [← dist_eq_norm] using (hL i).dist_le_mul z w
      _ = _ := by simp only [Finset.sum_mul,NNReal.coe_sum]
  refine ⟨LinearMap.range F,inferInstance,?_,?_,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hFi,Module.finrank_pi_fintype]
  · rintro _ ⟨v,rfl⟩
    obtain ⟨L,hv⟩ := hLip v
    exact ⟨actual_euclidean_weakH1_of_compact_Lipschitz K.compact isOpen_interior interior_subset
      hv.lipschitzOnWith,⟨L,hv⟩⟩
  · rintro _ ⟨v,rfl⟩ hv
    obtain ⟨i,hi⟩ : ∃ i, (v i : Plane → ℝ) ≠ 0 := by
      by_contra h
      apply hv
      have H : v=0 := by
        funext i
        exact Subtype.ext (by_contra fun h' => h ⟨i,h'⟩)
      rw [H,map_zero]
    have hB (j : ι) : IntegrableOn (fun z => ((v j : Plane → ℝ) z)^2) (frontier K.carrier)
        (Measure.hausdorffMeasure 1) := by
      obtain ⟨L,hL⟩ := (hA j (v j) (v j).property).2.1
      exact K.actual_body_boundary_square_integrable_of_global_lip hL
    change K.actualSteklovProbeForm t (K.actualCellProbeSum fun j => v j) < 0
    rw [K.actual_closed_collar_sum_forms_add t S (fun j => v j) hS hD (hSup v)
      (fun j => (hA j (v j) (v j).property).1) hB]
    calc
      _ < ∑ _j : ι, (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro j _
          by_cases e : (v j : Plane → ℝ) = 0
          · simp [e,actualSteklovProbeForm,actualBodyBoundaryMass,actualEuclideanWeakEnergy,lineDeriv]
          · exact (hNeg j (v j) (v j).property e).le
        · exact ⟨i,Finset.mem_univ i,hNeg i (v i) (v i).property hi⟩
      _ = _ := by simp
  · rintro _ ⟨v,rfl⟩ hv hae
    exact hv (by rw [hQsum v hae,map_zero])
  · rintro _ ⟨v,rfl⟩ z hz hZ
    change K.actualCellProbeSum (fun i => v i) z=0
    unfold actualCellProbeSum
    exact Finset.sum_eq_zero (fun i _ => hSup v i z hz (hZ i))

#print axioms actual_closed_collar_sum_forms_add
#print axioms actual_closed_disjoint_collar_spaces_assemble
end DiameterAlignedBody
end SharpSteklov
