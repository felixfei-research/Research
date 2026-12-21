import SteklovConvexThinChart

/-!
Gluing the actual finite-dimensional negative spaces in disjoint
Euclidean diameter windows. Pointwise support separates the true trace
vectors. Independent of their chosen coefficients, the real bulk energy
and the real boundary mass split exactly, not just for basis vectors.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators NNReal

namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)
variable {ι : Type*} [Fintype ι]
variable (l r : ι → ℝ)

def actualCellProbeSum (_K : DiameterAlignedBody) (v : ι → Plane → ℝ) (z : Plane) : ℝ := ∑ i, v i z

def actualCellSumLinear (V : ι → Submodule ℝ (Plane → ℝ)) :
    ((i : ι) → V i) →ₗ[ℝ] (Plane → ℝ) where
  toFun v := K.actualCellProbeSum fun i => v i
  map_add' v w := by
    funext z
    change (∑ i, ((v i : Plane → ℝ) z+(w i : Plane → ℝ) z)) =
      (∑ i, (v i : Plane → ℝ) z)+(∑ i, (w i : Plane → ℝ) z)
    rw [Finset.sum_add_distrib]
  map_smul' b v := by
    funext z
    change (∑ i, b*((v i : Plane → ℝ) z)) = b*(∑ i, (v i : Plane → ℝ) z)
    rw [Finset.mul_sum]

private theorem actualCellProbeSum_apply_single (v : ι → Plane → ℝ)
    (hD : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hSup : ∀ i z, euclideanX z ∉ Ioo (l i) (r i) → v i z = 0)
    (z : Plane) (i : ι) (hi : euclideanX z ∈ Ioo (l i) (r i)) :
    K.actualCellProbeSum v z = v i z := by
  classical
  unfold actualCellProbeSum
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact hSup j z (fun hj' => Set.disjoint_left.mp (hD hj.symm) hi hj')
  · simp

theorem actualCellSumLinear_injective (V : ι → Submodule ℝ (Plane → ℝ))
    (hD : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hSup : ∀ i u, u ∈ V i → ∀ z, euclideanX z ∉ Ioo (l i) (r i) → u z = 0)
    (hT : ∀ i u, u ∈ V i → u ≠ 0 → ∃ z ∈ frontier K.carrier,
      euclideanX z ∈ Ioo (l i) (r i) ∧ u z ≠ 0) :
    Function.Injective (K.actualCellSumLinear V) := by
  intro v w hEq
  by_contra h
  let f := v-w
  have hF : f ≠ 0 := sub_ne_zero.mpr h
  have h0 : K.actualCellSumLinear V f = 0 := by dsimp [f]; rw [map_sub,hEq,sub_self]
  have hex : ∃ i, f i ≠ 0 := by
    by_contra hn
    apply hF
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hex
  have hu : (f i : Plane → ℝ) ≠ 0 := fun e => hi (Subtype.ext e)
  obtain ⟨z,_,hz,hValue⟩ := hT i (f i) (f i).property hu
  have ht := K.actualCellProbeSum_apply_single l r (fun j => (f j : Plane → ℝ)) hD
    (fun j => hSup j (f j) (f j).property) z i hz
  change K.actualCellSumLinear V f z = (f i : Plane → ℝ) z at ht
  rw [h0] at ht
  exact hValue ht.symm

private theorem actualCellProbeSum_lipschitz (v : ι → Plane → ℝ)
    (hL : ∀ i, ∃ L, LipschitzOnWith L (v i) K.carrier) :
    ∃ L, LipschitzOnWith L (K.actualCellProbeSum v) K.carrier := by
  classical
  choose L hL using hL
  refine ⟨∑ i,L i,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  simp only [actualCellProbeSum,Real.dist_eq,← Finset.sum_sub_distrib,← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i,(L i : ℝ)*dist z w := Finset.sum_le_sum fun i _ => by
      simpa only [← dist_eq_norm] using (hL i).dist_le_mul z hz w hw
    _ = _ := by simp only [Finset.sum_mul,NNReal.coe_sum]

private theorem actualCellProbeSum_square (v : ι → Plane → ℝ)
    (hD : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hSup : ∀ i z, euclideanX z ∉ Ioo (l i) (r i) → v i z = 0)
    (z : Plane) : (K.actualCellProbeSum v z)^2 = ∑ i,(v i z)^2 := by
  classical
  by_cases e : ∃ i, euclideanX z ∈ Ioo (l i) (r i)
  · obtain ⟨i,hi⟩ := e
    rw [K.actualCellProbeSum_apply_single l r v hD hSup z i hi,Finset.sum_eq_single i]
    · intro j _ hj
      rw [hSup j z (fun hj' => Set.disjoint_left.mp (hD hj.symm) hi hj'),zero_pow (by norm_num : (2:ℕ)≠0)]
    · simp
  · simp only [not_exists] at e
    have h0 (i) : v i z = 0 := hSup i z (e i)
    simp only [actualCellProbeSum,h0,Finset.sum_const_zero,zero_pow (by norm_num : (2:ℕ)≠0)]

private theorem locally_zero_outside_closed_cell (v : ι → Plane → ℝ)
    (hSup : ∀ i z, euclideanX z ∉ Ioo (l i) (r i) → v i z = 0)
    (z : Plane) (i : ι) (hZ : euclideanX z ∉ Icc (l i) (r i)) :
    v i =ᶠ[𝓝 z] (fun _ => 0) := by
  have hOpen : IsOpen (euclideanX ⁻¹' (Icc (l i) (r i))ᶜ) :=
    isClosed_Icc.isOpen_compl.preimage euclideanX_lipschitz.continuous
  filter_upwards [hOpen.mem_nhds hZ] with w hw
  exact hSup i w (fun hi => hw ⟨hi.1.le,hi.2.le⟩)

private theorem actualCellProbeSum_locality (v : ι → Plane → ℝ)
    (hD : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hSup : ∀ i z, euclideanX z ∉ Ioo (l i) (r i) → v i z = 0)
    (z : Plane) (d : Plane)
    (hNoCut : ∀ i, euclideanX z ≠ l i ∧ euclideanX z ≠ r i) :
    (lineDeriv ℝ (K.actualCellProbeSum v) z d)^2 = ∑ i,(lineDeriv ℝ (v i) z d)^2 := by
  classical
  have hZ (j : ι) (hj : euclideanX z ∉ Ioo (l j) (r j)) :
      v j =ᶠ[𝓝 z] (fun _ => 0) :=
    locally_zero_outside_closed_cell l r v hSup z j
      (fun hI => hj ⟨lt_of_le_of_ne hI.1 (hNoCut j).1.symm,lt_of_le_of_ne hI.2 (hNoCut j).2⟩)
  have hDz (j : ι) (hj : euclideanX z ∉ Ioo (l j) (r j)) : lineDeriv ℝ (v j) z d = 0 := by
    rw [(hZ j hj).lineDeriv_eq]
    simp [lineDeriv]
  by_cases e : ∃ i, euclideanX z ∈ Ioo (l i) (r i)
  · obtain ⟨i,hi⟩ := e
    have ho : IsOpen (euclideanX ⁻¹' Ioo (l i) (r i)) :=
      isOpen_Ioo.preimage euclideanX_lipschitz.continuous
    have hEq : K.actualCellProbeSum v =ᶠ[𝓝 z] v i := by
      filter_upwards [ho.mem_nhds hi] with w hw
      exact K.actualCellProbeSum_apply_single l r v hD hSup w i hw
    rw [hEq.lineDeriv_eq,Finset.sum_eq_single i]
    · intro j _ hj
      rw [hDz j (fun hj' => Set.disjoint_left.mp (hD hj.symm) hi hj'),zero_pow (by norm_num : (2:ℕ)≠0)]
    · simp
  · simp only [not_exists] at e
    have hEq : K.actualCellProbeSum v =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [eventually_all.2 (fun j => hZ j (e j))] with w hw
      simp only [actualCellProbeSum,hw,Finset.sum_const_zero]
    rw [hEq.lineDeriv_eq]
    have h0 (i) : lineDeriv ℝ (v i) z d = 0 := hDz i (e i)
    have hz0 : lineDeriv ℝ (fun _ : Plane => (0 : ℝ)) z d = 0 := by simp [lineDeriv]
    simp only [hz0,h0,Finset.sum_const_zero,zero_pow (by norm_num : (2:ℕ)≠0)]

theorem actualCellProbeSum_form_add (t : ℝ) (v : ι → Plane → ℝ)
    (hD : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hSup : ∀ i z, euclideanX z ∉ Ioo (l i) (r i) → v i z = 0)
    (hH : ∀ i, EuclideanWeakH1 (interior K.carrier) (v i))
    (hB : ∀ i, IntegrableOn (fun z => (v i z)^2) (frontier K.carrier) (Measure.hausdorffMeasure 1)) :
    K.actualSteklovProbeForm t (K.actualCellProbeSum v) = ∑ i,K.actualSteklovProbeForm t (v i) := by
  classical
  have hBulk : actualEuclideanWeakEnergy (interior K.carrier) (K.actualCellProbeSum v) =
      ∑ i,actualEuclideanWeakEnergy (interior K.carrier) (v i) := by
    let F (i : ι) (z : Plane) :=
      (lineDeriv ℝ (v i) z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))^2 +
      (lineDeriv ℝ (v i) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))^2
    have hF (i : ι) : Integrable (F i) (volume.restrict (interior K.carrier)) :=
      ((hH i).2 0).1.integrable_sq.add ((hH i).2 1).1.integrable_sq
    have hInt := integral_finset_sum (f := F) Finset.univ (fun i _ => hF i)
    change actualEuclideanWeakEnergy (interior K.carrier) (K.actualCellProbeSum v) =
      ∑ i, ∫ z in interior K.carrier, F i z
    rw [← hInt]
    unfold actualEuclideanWeakEnergy
    apply integral_congr_ae
    have hAE : ∀ᵐ z ∂(volume : Measure Plane), ∀ i, euclideanX z ≠ l i ∧ euclideanX z ≠ r i :=
      ae_all_iff.2 fun i => (euclidean_ae_not_vertical (l i)).and (euclidean_ae_not_vertical (r i))
    filter_upwards [ae_restrict_of_ae hAE] with z hz
    change (lineDeriv ℝ (K.actualCellProbeSum v) z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))^2 +
      (lineDeriv ℝ (K.actualCellProbeSum v) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))^2 =
        ∑ i, F i z
    simp only [F]
    rw [K.actualCellProbeSum_locality l r v hD hSup z _ hz,
      K.actualCellProbeSum_locality l r v hD hSup z _ hz,Finset.sum_add_distrib]
  have hMass : K.actualBodyBoundaryMass (K.actualCellProbeSum v) = ∑ i,K.actualBodyBoundaryMass (v i) := by
    unfold actualBodyBoundaryMass
    rw [← integral_finset_sum Finset.univ (fun i _ => hB i)]
    exact integral_congr_ae (Eventually.of_forall (K.actualCellProbeSum_square l r v hD hSup))
  unfold actualSteklovProbeForm
  rw [hBulk,hMass,Finset.mul_sum,Finset.sum_sub_distrib]

theorem actual_convex_disjoint_D_trial_assembly (t : ℝ)
    (V : ι → Submodule ℝ (Plane → ℝ))
    (hFin : ∀ i, FiniteDimensional ℝ (V i))
    (hD : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (hA : ∀ i v, v ∈ V i → EuclideanWeakH1 (interior K.carrier) v ∧
      (∃ L,LipschitzOnWith L v K.carrier) ∧
      IntegrableOn (fun z => (v z)^2) (frontier K.carrier) (Measure.hausdorffMeasure 1) ∧
      (∀ z : Plane, euclideanX z ∉ Ioo (l i) (r i) → v z = 0))
    (hNeg : ∀ i v, v ∈ V i → v ≠ 0 → K.actualSteklovProbeForm t v < 0)
    (hTrace : ∀ i v, v ∈ V i → v ≠ 0 →
      ∃ z ∈ frontier K.carrier, euclideanX z ∈ Ioo (l i) (r i) ∧ v z ≠ 0) :
    ∃ W : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = ∑ i, Module.finrank ℝ (V i) ∧
      (∀ v ∈ W, EuclideanWeakH1 (interior K.carrier) v ∧
        (∃ L,LipschitzOnWith L v K.carrier)) ∧
      (∀ v ∈ W, v ≠ 0 → K.actualSteklovProbeForm t v < 0) ∧
      (∀ v ∈ W, v ≠ 0 → ¬ v =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] (fun _ => 0)) := by
  classical
  letI : ∀ i, FiniteDimensional ℝ (V i) := hFin
  let F := K.actualCellSumLinear V
  have hSup (i) (v) (hv : v ∈ V i) := (hA i v hv).2.2.2
  have hFi := K.actualCellSumLinear_injective l r V hD hSup hTrace
  have hS (v : (i : ι) → V i) : EuclideanWeakH1 (interior K.carrier) (F v) ∧
      (∃ L,LipschitzOnWith L (F v) K.carrier) := by
    obtain ⟨L,hL⟩ := K.actualCellProbeSum_lipschitz (fun i => v i) (fun i => (hA i (v i) (v i).property).2.1)
    exact ⟨actual_euclidean_weakH1_of_compact_Lipschitz K.compact isOpen_interior interior_subset hL,⟨L,hL⟩⟩
  have hvIndex (v : (i : ι) → V i) (hNZ : F v ≠ 0) : ∃ i, (v i : Plane → ℝ) ≠ 0 := by
    by_contra hn
    have e : v = 0 := by
      funext i
      by_cases h0 : (v i : Plane → ℝ) = 0
      · exact Subtype.ext h0
      · exact (hn ⟨i,h0⟩).elim
    exact hNZ (by rw [e,map_zero])
  refine ⟨LinearMap.range F,inferInstance,?_,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hFi,Module.finrank_pi_fintype]
  · rintro u ⟨v,rfl⟩
    exact hS v
  · rintro u ⟨v,rfl⟩ hNon
    obtain ⟨i,hi⟩ := hvIndex v hNon
    change K.actualSteklovProbeForm t (K.actualCellProbeSum fun j => v j) < 0
    rw [K.actualCellProbeSum_form_add l r t _ hD (fun j => hSup j (v j) (v j).property)
      (fun j => (hA j (v j) (v j).property).1) (fun j => (hA j (v j) (v j).property).2.2.1)]
    calc
      _ < ∑ _j : ι, (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : (v j : Plane → ℝ) = 0
          · simp [hj,actualSteklovProbeForm,actualEuclideanWeakEnergy,actualBodyBoundaryMass,lineDeriv]
          · exact (hNeg j (v j) (v j).property hj).le
        · exact ⟨i,Finset.mem_univ i,hNeg i (v i) (v i).property hi⟩
      _ = _ := Finset.sum_const_zero
  · rintro u ⟨v,rfl⟩ hNon hAe
    obtain ⟨i,hi⟩ := hvIndex v hNon
    obtain ⟨z,hz,hX,hNZ⟩ := hTrace i (v i) (v i).property hi
    obtain ⟨L,hL⟩ := (hS v).2
    have h0 := K.continuous_body_eq_of_ae_interior hL.continuousOn continuousOn_const hAe
    have hZ : z ∈ K.carrier := by
      have hzz : z ∈ closure K.carrier := hz.1
      simpa only [K.compact.isClosed.closure_eq] using hzz
    have he := K.actualCellProbeSum_apply_single l r (fun j => (v j : Plane → ℝ)) hD
      (fun j => hSup j (v j) (v j).property) z i hX
    exact hNZ (he.symm.trans (h0 hZ))

#print axioms actualCellProbeSum_form_add
#print axioms actual_convex_disjoint_D_trial_assembly

end DiameterAlignedBody
end SharpSteklov
