import NativeFockR65
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Exact pair-interference integral for bosonic creation, on physical
coordinates rather than a postulated canonical commutation law. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def Bosonic {n : ℕ} (ψ : Sector n → E) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) (z : Sector n), ψ (z ∘ e) = ψ z

omit [CompleteSpace E] in
theorem bosonic_insert {n : ℕ} (ψ : Sector (n+1) → E) (hψ : Bosonic ψ)
    (i : Fin (n+1)) (x : PhysSpace) (z : Sector n) :
    ψ (Fin.insertNth i x z) = ψ (Fin.cons x z) := by
  let t : Fin (n+1) → Fin (n+1) := Fin.cons i i.succAbove
  have ht : Function.Injective t := by
    intro a b
    refine Fin.cases (motive := fun a => t a = t b → a = b) ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · simp only [t, Fin.cons_zero, Fin.cons_succ] at hab
      exact (Fin.succAbove_ne i b' hab.symm).elim
    · simp only [t, Fin.cons_zero, Fin.cons_succ] at hab
      exact (Fin.succAbove_ne i a' hab).elim
    · simp only [t, Fin.cons_succ] at hab
      exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
  let e := Equiv.ofBijective t (Finite.injective_iff_bijective.mp ht)
  have he : (Fin.insertNth i x z) ∘ e = Fin.cons x z := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [e, t, Fin.insertNth_apply_same]
    · simp [e, t, Fin.insertNth_apply_succAbove]
  rw [← he, hψ]

def crossChart {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) :
    Sector n × (PhysSpace × PhysSpace) ≃ᵐ Sector (n+2) :=
  (MeasurableEquiv.prodComm : Sector n × (PhysSpace × PhysSpace) ≃ᵐ (PhysSpace × PhysSpace) × Sector n).trans
    ((MeasurableEquiv.prodAssoc : (PhysSpace × PhysSpace) × Sector n ≃ᵐ PhysSpace × (PhysSpace × Sector n)).trans
      (((MeasurableEquiv.refl PhysSpace).prodCongr (slot k).symm).trans (slot i).symm))

theorem crossChart_mp {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1)) :
    MeasurePreserving (crossChart i k) ((ν n).prod ((volume : Measure PhysSpace).prod volume)) (ν (n+2)) := by
  exact ((slot_mp i).symm _).comp
    (((MeasurePreserving.id (volume : Measure PhysSpace)).prod ((slot_mp k).symm _)).comp
      ((measurePreserving_prodAssoc _ _ _).comp Measure.measurePreserving_swap))

theorem crossChart_apply {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1))
    (z : Sector n) (x y : PhysSpace) :
    crossChart i k (z,x,y) = Fin.insertNth i x (Fin.insertNth k y z) := rfl

omit [CompleteSpace E] in
theorem actual_pair_placement {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector (n+1) → E)
    (hψ : Bosonic ψ) (i : Fin (n+2)) (k : Fin (n+1))
    (z : Sector n) (x y : PhysSpace) :
    inner ℝ (placement f ψ i (crossChart i k (z,x,y)))
      (placement f ψ (i.succAbove k) (crossChart i k (z,x,y))) =
    inner ℝ (f x • ψ (Fin.cons x z)) (f y • ψ (Fin.cons y z)) := by
  let w : Sector (n+2) := Fin.insertNth i x (Fin.insertNth k y z)
  have hi : i.removeNth w = Fin.insertNth k y z := Fin.removeNth_insertNth _ _ _
  have hj : (i.succAbove k).removeNth w = (k.predAbove i).insertNth x z := by
    symm
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · change x = w ((i.succAbove k).succAbove (k.predAbove i))
      rw [Fin.succAbove_succAbove_predAbove]
      simp [w]
    · rw [← Fin.removeNth_removeNth_eq_swap w k i, hi, Fin.removeNth_insertNth]
  simp only [crossChart_apply, placement]
  change inner ℝ (f (w i) • ψ (i.removeNth w))
    (f (w (i.succAbove k)) • ψ ((i.succAbove k).removeNth w)) = _
  rw [hi, hj, bosonic_insert _ hψ, bosonic_insert _ hψ]
  simp only [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (ψ (Fin.cons y z)) (ψ (Fin.cons x z))]

theorem integrable_pair {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (u v : Y → E) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (u x) (v x)) μ := by
  have hh := hu.norm.integrable_mul hv.norm
  exact hh.mono' (hu.1.inner hv.1) (Filter.Eventually.of_forall fun x => by
    exact norm_inner_le_norm _ _)

/-- Actual creation interference equals the annihilation squared norm.
The only symmetry premise is ordinary permutation symmetry of phonons. -/
theorem cross_placement_integral {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector (n+1) → E)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν (n+1))) (hs : Bosonic ψ)
    (i j : Fin (n+2)) (hij : i ≠ j) :
    (∫ w, inner ℝ (placement f ψ i w) (placement f ψ j w) ∂ν (n+2)) =
      ∫ z, ‖contraction f ψ z‖ ^ 2 ∂ν n := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let μ : Measure PhysSpace := volume
  let I : Sector (n+2) → ℝ := fun w => inner ℝ (placement f ψ i w) (placement f ψ (i.succAbove k) w)
  have hI : Integrable I (ν (n+2)) :=
    integrable_pair _ _ (placement_memLp_norm i f ψ hf hψ).1
      (placement_memLp_norm (i.succAbove k) f ψ hf hψ).1
  let g : Sector n → PhysSpace → E := fun z x => f x • ψ (Fin.cons x z)
  let K : Sector n × (PhysSpace × PhysSpace) → ℝ := fun w => inner ℝ (g w.1 w.2.1) (g w.1 w.2.2)
  have hK : K = I ∘ crossChart i k := by
    funext w
    exact (actual_pair_placement f ψ hs i k w.1 w.2.1 w.2.2).symm
  have hKi : Integrable K ((ν n).prod (μ.prod μ)) := by
    rw [hK]
    exact (crossChart_mp i k).integrable_comp hI.1 |>.2 hI
  have hslice : ∀ᵐ z ∂ν n, MemLp (fun x => ψ (Fin.cons x z)) 2 μ := by
    let e := (MeasurableEquiv.prodComm : Sector n × PhysSpace ≃ᵐ PhysSpace × Sector n).trans (slot (0 : Fin (n+1))).symm
    have he : MeasurePreserving e ((ν n).prod μ) (ν (n+1)) :=
      ((slot_mp (0 : Fin (n+1))).symm _).comp Measure.measurePreserving_swap
    have hep : (fun w : Sector n × PhysSpace => ψ (Fin.cons w.2 w.1)) = ψ ∘ e := by
      funext w
      change ψ (Fin.cons w.2 w.1) = ψ (Fin.insertNth (0 : Fin (n+1)) w.2 w.1)
      rw [Fin.insertNth_zero]
      rfl
    have hp := hψ.comp_measurePreserving he
    rw [←hep] at hp
    filter_upwards [(memLp_two_iff_integrable_sq_norm hp.1).1 hp |>.prod_right_ae, hp.1.prodMk_left] with z hz hm
    exact (memLp_two_iff_integrable_sq_norm hm).2 hz
  have hg : ∀ᵐ z ∂ν n, Integrable (g z) μ := by
    filter_upwards [hslice] with z hz
    exact (hf.norm.integrable_mul hz.norm).mono' (hf.1.smul hz.1)
      (Filter.Eventually.of_forall fun x => by simp [g,norm_smul])
  change (∫ w, I w ∂ν (n+2)) = _
  rw [← (crossChart_mp i k).integral_comp (crossChart i k).measurableEmbedding I]
  change (∫ w, (I ∘ crossChart i k) w ∂(ν n).prod (μ.prod μ)) = _
  rw [←hK, integral_prod K hKi]
  apply integral_congr_ae
  filter_upwards [hKi.prod_right_ae, hg] with z hz hgz
  rw [integral_prod _ hz]
  change (∫ x, ∫ y, inner ℝ (g z x) (g z y) ∂μ ∂μ) = ‖∫ x, g z x ∂μ‖ ^ 2
  simp_rw [integral_inner hgz]
  rw [← real_inner_self_eq_norm_sq]
  rw [show (fun x => inner ℝ (g z x) (∫ y, g z y ∂μ)) =
      (fun x => inner ℝ (∫ y, g z y ∂μ) (g z x)) from funext fun x => real_inner_comm _ _]
  rw [integral_inner hgz]

end NeutralFrohlichFock
