import BoseExactDyson
import BoseShuffleReindex

open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 4500000

variable {E : Type*} [Fintype E]
variable {N : ℕ} {length : E → ℕ}

def manyBondFlatten (idx : (Σ e, Fin (length e)) ≃ Fin N) :
    (∀ e, Times (length e)) ≃ᵐ Times N where
  toFun x i := x (idx.symm i).1 (idx.symm i).2
  invFun x e i := x (idx ⟨e,i⟩)
  left_inv x := by
    funext e i
    have h : idx.symm (idx ⟨e,i⟩) = ⟨e,i⟩ := idx.symm_apply_apply _
    exact congrArg (fun j => x j.1 j.2) h
  right_inv x := by funext i; simp
  measurable_toFun := measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply (idx.symm i).2).comp (measurable_pi_apply (idx.symm i).1))
  measurable_invFun := measurable_pi_lambda _ (fun e => measurable_pi_lambda _ (fun i =>
    measurable_pi_apply (idx ⟨e,i⟩)))

@[simp] theorem manyBondFlatten_inverse_apply (idx : (Σ e, Fin (length e)) ≃ Fin N)
    (x : Times N) (e : E) (i : Fin (length e)) :
    (manyBondFlatten idx).symm x e i = x (idx ⟨e,i⟩) := rfl

theorem manyBond_flatten_preserves_volume (idx : (Σ e, Fin (length e)) ≃ Fin N) :
    MeasurePreserving (manyBondFlatten idx)
      (Measure.pi (fun e => (volume : Measure (Times (length e))))) volume := by
  constructor
  · exact (manyBondFlatten idx).measurable
  · change Measure.map (manyBondFlatten idx)
      (Measure.pi (fun e => (volume : Measure (Times (length e))))) =
      Measure.pi (fun _ : Fin N => (volume : Measure ℝ))
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply (manyBondFlatten idx).measurable (MeasurableSet.univ_pi hS)]
    have he : manyBondFlatten idx ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun e => Set.univ.pi (fun i => S (idx ⟨e,i⟩))) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_univ_pi]
      constructor
      · intro h e i
        have equ : idx.symm (idx ⟨e,i⟩) = ⟨e,i⟩ := idx.symm_apply_apply _
        have h' := h (idx ⟨e,i⟩)
        change x (idx.symm (idx ⟨e,i⟩)).1 (idx.symm (idx ⟨e,i⟩)).2 ∈ S (idx ⟨e,i⟩) at h'
        rwa [equ] at h' 
      · intro h i
        have h' := h (idx.symm i).1 (idx.symm i).2
        have equ : idx ⟨(idx.symm i).1,(idx.symm i).2⟩ = i := idx.apply_symm_apply i
        change x (idx.symm i).1 (idx.symm i).2 ∈ S (idx ⟨(idx.symm i).1,(idx.symm i).2⟩) at h'
        rwa [equ] at h' 
    rw [he,Measure.pi_pi]
    simp_rw [show ∀ e, (volume : Measure (Times (length e))) =
      Measure.pi (fun _ : Fin (length e) => (volume : Measure ℝ)) from fun _ => rfl,Measure.pi_pi]
    calc
      _ = ∏ j : (Σ e, Fin (length e)), volume (S (idx j)) := by rw [Fintype.prod_sigma]
      _ = _ := idx.prod_comp (fun i => volume (S i))

def manyBondLocalSimplex (idx : (Σ e, Fin (length e)) ≃ Fin N) : Set (Times N) :=
  {x | ∀ e, (fun i => x (idx ⟨e,i⟩)) ∈ timeSimplex (length e) 1}

lemma measurable_manyBondLocalSimplex (idx : (Σ e, Fin (length e)) ≃ Fin N) :
    MeasurableSet (manyBondLocalSimplex idx) := by
  classical
  have he : manyBondLocalSimplex idx = ⋂ e, (fun x : Times N => fun i => x (idx ⟨e,i⟩)) ⁻¹'
    timeSimplex (length e) 1 := by ext; simp [manyBondLocalSimplex]
  rw [he]
  exact MeasurableSet.iInter (fun e => (simplex_measurable _ _).preimage
    (measurable_pi_lambda _ (fun i => measurable_pi_apply (idx ⟨e,i⟩))))

def manyBondValid (idx : (Σ e, Fin (length e)) ≃ Fin N) (p : Equiv.Perm (Fin N)) : Prop :=
  ∀ e, StrictMono (fun i => p.symm (idx ⟨e,i⟩))

lemma manyBond_local_iff_valid (idx : (Σ e, Fin (length e)) ≃ Fin N)
    (p : Equiv.Perm (Fin N)) (x : Times N) (hx : x ∈ shuffleChamber p 1) :
    x ∈ manyBondLocalSimplex idx ↔ manyBondValid idx p := by
  obtain ⟨hs,hb⟩ := hx
  constructor
  · intro h e i j hij
    apply hs.lt_iff_lt.mp
    change x (p (p.symm (idx ⟨e,i⟩))) < x (p (p.symm (idx ⟨e,j⟩)))
    simpa using (h e).1 hij
  · intro h e
    refine ⟨?_,fun i => ?_⟩
    · intro i j hij
      have h' := hs (h e hij)
      simpa [Function.comp_def] using h'
    · simpa [Function.comp_def] using hb (p.symm (idx ⟨e,i⟩))

lemma pairwise_manyBond_shuffle_chambers :
    Pairwise (fun p q : Equiv.Perm (Fin N) => Disjoint (shuffleChamber p 1) (shuffleChamber q 1)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hp hq
  have hx := time_chamber_partition_pointwise.mp (Set.mem_iUnion.mpr ⟨p,hp⟩)
  exact hpq (((distinct_chronology hx.1 hx.2).unique hp hq))

def manyBondSortEquiv (p : Equiv.Perm (Fin N)) : Times N ≃ᵐ Times N :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) p.symm

lemma manyBondSortEquiv_apply (p : Equiv.Perm (Fin N)) (x : Times N) :
    manyBondSortEquiv p x = x ∘ p := by
  funext i
  change Equiv.piCongrLeft (fun _ : Fin N => ℝ) p.symm x i = (x ∘ p) i
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp

theorem manyBond_flat_chamber_reindex (idx : (Σ e, Fin (length e)) ≃ Fin N)
    (p : Equiv.Perm (Fin N)) (hp : manyBondValid idx p) (F : Times N → ℝ≥0∞) :
    (∫⁻ x in shuffleChamber p 1, F (x ∘ p) ∂((volume : Measure (Times N)).restrict (manyBondLocalSimplex idx))) =
      ∫⁻ x in timeSimplex N 1, F x := by
  let e := manyBondSortEquiv p
  have hP : MeasurePreserving e (volume : Measure (Times N)) volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) p.symm
  have he : shuffleChamber p 1 = e ⁻¹' timeSimplex N 1 := by
    ext x
    change x ∘ p ∈ timeSimplex N 1 ↔ e x ∈ timeSimplex N 1
    rw [manyBondSortEquiv_apply]
  have hsub : shuffleChamber p 1 ⊆ manyBondLocalSimplex idx := fun x hx =>
    (manyBond_local_iff_valid idx p x hx).mpr hp
  rw [Measure.restrict_restrict (measurable_shuffleChamber _ _),Set.inter_eq_left.mpr hsub,he]
  simp_rw [← manyBondSortEquiv_apply p]
  exact ((hP.restrict_preimage_emb e.measurableEmbedding _).lintegral_map_equiv F e).symm

/-- The actual many-channel chronological partition on flat time coordinates.
Every admissible order maps to the single globally ordered simplex with unit Jacobian. -/
theorem manyBond_flat_exact_chronology (idx : (Σ e, Fin (length e)) ≃ Fin N)
    (F : Equiv.Perm (Fin N) → Times N → ℝ≥0∞) :
    (∫⁻ x in manyBondLocalSimplex idx, F (Tuple.sort x) (x ∘ Tuple.sort x)) =
      ∑' p : Equiv.Perm (Fin N), if manyBondValid idx p then
        ∫⁻ z in timeSimplex N 1, F p z else 0 := by
  classical
  let U := manyBondLocalSimplex idx
  let ν := (volume : Measure (Times N)).restrict U
  let g (x : Times N) := F (Tuple.sort x) (x ∘ Tuple.sort x)
  have hU : ∀ᵐ x ∂ν, x ∈ ⋃ p : Equiv.Perm (Fin N), shuffleChamber p 1 := by
    filter_upwards [ae_restrict_mem (measurable_manyBondLocalSimplex idx),
      ae_restrict_of_ae (ae_times_injective N)] with x hx hi
    apply time_chamber_partition_pointwise.mpr
    refine ⟨hi,fun i => ?_⟩
    simpa using (hx (idx.symm i).1).2 (idx.symm i).2
  change (∫⁻ x,g x ∂ν) = _
  calc
    _ = ∫⁻ x in ⋃ p : Equiv.Perm (Fin N), shuffleChamber p 1, g x ∂ν := by
      rw [Measure.restrict_eq_self_of_ae_mem hU]
    _ = _ := by
      rw [lintegral_iUnion (fun p => measurable_shuffleChamber p 1) pairwise_manyBond_shuffle_chambers]
      apply tsum_congr
      intro p
      by_cases hp : manyBondValid idx p
      · rw [if_pos hp,← manyBond_flat_chamber_reindex idx p hp (F p)]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurable_shuffleChamber p 1)] with x hx
        have h := time_chamber_partition_pointwise.mp (Set.mem_iUnion.mpr ⟨p,hx⟩)
        have ht := (distinct_chronology h.1 h.2).unique hx
          (show x ∈ shuffleChamber (Tuple.sort x) 1 from
            ⟨(Tuple.monotone_sort x).strictMono_of_injective (h.1.comp (Tuple.sort x).injective),
             fun i => h.2 _⟩)
        simp [g,ht]
      · rw [if_neg hp]
        have he : shuffleChamber p 1 ∩ U = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact hp ((manyBond_local_iff_valid idx p x hx.1).mp hx.2)
        unfold ν
        rw [Measure.restrict_restrict (measurable_shuffleChamber p 1),he,Measure.restrict_empty,lintegral_zero_measure]

theorem manyBond_flatten_preserves_local_sectors (idx : (Σ e, Fin (length e)) ≃ Fin N) :
    MeasurePreserving (manyBondFlatten idx)
      (Measure.pi (fun e => (volume : Measure (Times (length e))).restrict (timeSimplex (length e) 1)))
      ((volume : Measure (Times N)).restrict (manyBondLocalSimplex idx)) := by
  have he : (manyBondFlatten idx) ⁻¹' manyBondLocalSimplex idx =
      univ.pi (fun e => timeSimplex (length e) 1) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,manyBondLocalSimplex,mem_setOf_eq]
    have hd (e : E) :
        (fun i => manyBondFlatten idx x (idx ⟨e,i⟩)) = x e := by
      funext i
      change x (idx.symm (idx ⟨e,i⟩)).1 (idx.symm (idx ⟨e,i⟩)).2 = x e i
      exact congrArg (fun j => x j.1 j.2) (idx.symm_apply_apply _)
    simp_rw [hd]
  rw [← Measure.restrict_pi_pi]
  have h := (manyBond_flatten_preserves_volume idx).restrict_preimage_emb
    (manyBondFlatten idx).measurableEmbedding (manyBondLocalSimplex idx)
  rw [he] at h
  exact h

theorem manyBond_product_exact_chronology (idx : (Σ e, Fin (length e)) ≃ Fin N)
    (F : Equiv.Perm (Fin N) → Times N → ℝ≥0∞) :
    (∫⁻ x, F (Tuple.sort (manyBondFlatten idx x))
        (manyBondFlatten idx x ∘ Tuple.sort (manyBondFlatten idx x))
        ∂(Measure.pi (fun e => (volume : Measure (Times (length e))).restrict
          (timeSimplex (length e) 1)))) =
      ∑' p : Equiv.Perm (Fin N), if manyBondValid idx p then
        ∫⁻ z in timeSimplex N 1, F p z else 0 := by
  exact ((manyBond_flatten_preserves_local_sectors idx).lintegral_map_equiv
    (fun x => F (Tuple.sort x) (x ∘ Tuple.sort x)) (manyBondFlatten idx)).symm.trans
      (manyBond_flat_exact_chronology idx F)

#print axioms manyBond_product_exact_chronology

#print axioms manyBond_flat_exact_chronology
end BoseTransfer
