import AABPoissonFixedCut
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

def arrivalPrefix {X : Type*} (k : ℕ) (x : ℕ → X) : Fin k → X := fun i => x i
def arrivalSuffix {X : Type*} (k : ℕ) (x : ℕ → X) : ℕ → X := fun i => x (k+i)

theorem arrivalPrefix_measurable {X : Type*} [MeasurableSpace X] (k : ℕ) :
    Measurable (arrivalPrefix (X:=X) k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem arrivalSuffix_measurable {X : Type*} [MeasurableSpace X] (k : ℕ) :
    Measurable (arrivalSuffix (X:=X) k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (k+i)

theorem iid_arrivalSuffix_law {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (arrivalSuffix k) =
      Measure.infinitePi fun _ : ℕ => ρ := by
  let μ := Measure.infinitePi fun _ : ℕ => ρ
  have hi : iIndepFun (fun i (x : ℕ→X) => x i) μ :=
    iIndepFun_infinitePi (μ:=fun _ : ℕ => ρ) (fun _ => measurable_id)
  have H := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i : ℕ => measurable_pi_apply (k+i))).mp
      (hi.precomp (g:=fun i => k+i) (fun _ _ h => Nat.add_left_cancel h))
  change μ.map (arrivalSuffix k) = _ at H
  have E (i : ℕ) : μ.map (fun (p : ℕ→X) => p (k+i)) = ρ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) (k+i)).map_eq
  simpa only [E] using H

theorem iid_arrivalPrefix_indep_suffix {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (k : ℕ) :
    IndepFun (arrivalPrefix k) (arrivalSuffix k) (Measure.infinitePi fun _ : ℕ => ρ) := by
  let μ := Measure.infinitePi fun _ : ℕ => ρ
  let m (i : ℕ) : MeasurableSpace (ℕ→X) :=
    MeasurableSpace.comap (fun p => p i) inferInstance
  have hi : iIndepFun (fun i (x : ℕ→X) => x i) μ :=
    iIndepFun_infinitePi (μ:=fun _ : ℕ => ρ) (fun _ => measurable_id)
  have hind : iIndep m μ := hi.iIndep
  have hle (i : ℕ) : m i ≤ (inferInstance : MeasurableSpace (ℕ→X)) :=
    measurable_iff_comap_le.mp (measurable_pi_apply i)
  have hd : Disjoint (Set.Iio k) (Set.Ici k) :=
    Set.disjoint_left.mpr fun i ha hb => (not_lt_of_ge (show k ≤ i from hb)) (show i < k from ha)
  have I := indep_iSup_of_disjoint hle hind hd
  have H₁ : MeasurableSpace.comap (arrivalPrefix (X:=X) k) inferInstance ≤
      ⨆ i ∈ Set.Iio k, m i := by
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  have H₂ : MeasurableSpace.comap (arrivalSuffix (X:=X) k) inferInstance ≤
      ⨆ i ∈ Set.Ici k, m i := by
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    exact iSup_le fun i => le_iSup_of_le (k+i) (le_iSup_of_le (Nat.le_add_right k i) le_rfl)
  apply (Indep_iff _ _ _).mpr
  intro a b ha hb
  exact (Indep_iff _ _ _).mp I a b (H₁ a ha) (H₂ b hb)

/-- After any finite arrival index selected using only processed arrivals, the
unprocessed iid arrival increments/marks have their original independent law.
The identity is tested against every event split measurably by the stop index. -/
theorem iid_arrivalSuffix_regeneration {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (τ : (ℕ → X) → ℕ) (event : Set (ℕ → X))
    (hstop : ∀ k, MeasurableSet[MeasurableSpace.comap (arrivalPrefix (X:=X) k) inferInstance]
      (event ∩ {p | τ p = k}))
    (Q : Set (ℕ→X)) (hQ : MeasurableSet Q) :
    (Measure.infinitePi fun _ : ℕ => ρ)
        (event ∩ {p | arrivalSuffix (τ p) p ∈ Q}) =
      (Measure.infinitePi fun _ : ℕ => ρ) event *
      (Measure.infinitePi fun _ : ℕ => ρ) Q := by
  let μ := Measure.infinitePi fun _ : ℕ => ρ
  let S (k : ℕ) := event ∩ {p | τ p=k}
  let T (k : ℕ) := S k ∩ (arrivalSuffix k ⁻¹' Q)
  have hs (k : ℕ) : MeasurableSet (S k) :=
    (measurable_iff_comap_le.mp (arrivalPrefix_measurable (X:=X) k)) (S k) (hstop k)
  have hf (k : ℕ) : MeasurableSet (T k) := (hs k).inter ((arrivalSuffix_measurable k) hQ)
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun p hp hq => hij (hp.2.symm.trans hq.2)
  have he : Pairwise (Disjoint on T) := by
    intro i j hij
    exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  have eS : event = ⋃ k, S k := by ext p; simp [S,Set.mem_iUnion]
  have eT : event ∩ {p | arrivalSuffix (τ p) p ∈ Q} = ⋃ k,T k := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      exact Set.mem_iUnion.mpr ⟨τ p, ⟨⟨hp,rfl⟩,h⟩⟩
    · intro hp
      obtain ⟨k,hk,hQk⟩ := Set.mem_iUnion.mp hp
      exact ⟨hk.1,by change arrivalSuffix (τ p) p ∈ Q; rwa [hk.2]⟩
  have hp (k : ℕ) : μ (T k) = μ (S k) * μ Q := by
    have I := iid_arrivalPrefix_indep_suffix ρ k
    have H := (Indep_iff _ _ _).mp I (S k) (arrivalSuffix k ⁻¹' Q)
      (hstop k) ⟨Q,hQ,rfl⟩
    rw [← Measure.map_apply (arrivalSuffix_measurable k) hQ, iid_arrivalSuffix_law] at H
    exact H
  change μ (event ∩ _) = μ event * μ Q
  rw [eT, measure_iUnion he hf, eS, measure_iUnion hd hs]
  simp_rw [hp, ENNReal.tsum_mul_right]

#print axioms iid_arrivalSuffix_regeneration
end AABFluid
