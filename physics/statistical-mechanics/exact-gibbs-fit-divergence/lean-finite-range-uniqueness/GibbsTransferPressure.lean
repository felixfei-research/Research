import GibbsTransfer
import GibbsPressure
open scoped BigOperators
open Set Filter
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V] [Nonempty V]
variable (s t : E → V) (f : E → ℝ)
def connectedEdges {n : ℕ} (w : Fin n → E) : Prop :=
  ∀ i j, i.val+1=j.val → t (w i) = s (w j)
def rootedEdges {n : ℕ} (i : V) (w : Fin n → E) : Prop :=
  connectedEdges s t w ∧ ∀ a : Fin n, a.val=0 → s (w a)=i
def endOf (i : V) : {n : ℕ} → (Fin n → E) → V
  | 0, _ => i
  | n+1, w => t (w (Fin.last n))

theorem rooted_cons {n : ℕ} (i : V) (e : E) (w : Fin n → E) :
    rootedEdges s t i (Fin.cons e w) ↔ s e = i ∧ rootedEdges s t (t e) w := by
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨by simpa using hr 0 rfl,?_,?_⟩
    · intro a b h
      simpa using hc a.succ b.succ (by simpa using congrArg (fun n : ℕ => n+1) h)
    · intro a h
      have hh := hc 0 a.succ (by simp [h])
      simpa using hh.symm
  · rintro ⟨he,hc,hr⟩
    constructor
    · intro a b h
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp at h
        | succ b =>
          simp at h
          simpa using (hr b (by omega)).symm
      | succ a =>
        cases b using Fin.cases with
        | zero => simp at h
        | succ b =>
          simp
          exact hc a b (by simp at h; omega)
    · intro a h
      cases a using Fin.cases with
      | zero => simpa using he
      | succ a => simp at h

theorem end_cons {n : ℕ} (i : V) (e : E) (w : Fin n → E) :
    endOf t i (Fin.cons e w) = endOf t (t e) w := by
  cases n with
  | zero => rfl
  | succ n => simp [endOf]

noncomputable def rootZ (g : V → ℝ) (n : ℕ) (i : V) : ℝ := by
  classical
  exact ∑ w : Fin n → E, if rootedEdges s t i w then
    Real.exp (-(∑ j, f (w j))) * g (endOf t i w) else 0

theorem matApply_transfer_edges (g : V → ℝ) (i : V) :
    matApply (transfer s t f) g i =
      ∑ e : E, if s e=i then Real.exp (-f e) * g (t e) else 0 := by
  classical
  unfold matApply transfer
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : s e = i
  · simp [he,ite_mul,Finset.sum_ite_eq]
  · simp [he]

theorem rootZ_zero (g : V → ℝ) (i : V) : rootZ s t f g 0 i = g i := by
  classical
  have h (w : Fin 0 → E) : rootedEdges s t i w :=
    ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  simp [rootZ,h,endOf]

set_option maxHeartbeats 1400000 in
theorem rootZ_succ (g : V → ℝ) (n : ℕ) (i : V) :
    rootZ s t f g (n+1) i = matApply (transfer s t f) (rootZ s t f g n) i := by
  classical
  let eq : E × (Fin n → E) ≃ (Fin (n+1) → E) :=
    (Fin.consEquiv (fun _ : Fin (n+1) => E))
  unfold rootZ
  rw [matApply_transfer_edges]
  rw [← Equiv.sum_comp eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : s e=i
  · simp only [he,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [eq, Fin.consEquiv, Equiv.coe_fn_mk]
    simp only [rooted_cons,he,true_and,Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ,end_cons,neg_add,Real.exp_add,mul_ite,mul_zero,mul_assoc]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro w _
    dsimp only [eq, Fin.consEquiv, Equiv.coe_fn_mk]
    simp [rooted_cons,he]

theorem rootZ_eigen (g : V → ℝ) (l : ℝ)
    (hg : ∀ i, matApply (transfer s t f) g i = l*g i) (n : ℕ) (i : V) :
    rootZ s t f g n i = l^n * g i := by
  induction n generalizing i with
  | zero => simp [rootZ_zero]
  | succ n ih =>
    rw [rootZ_succ]
    have he : rootZ s t f g n = (l^n : ℝ) • g := funext (ih)
    rw [he,mat_apply_smul,hg,pow_succ]
    ring

theorem rootZ_total_partition (n : ℕ) :
    (∑ i : V, rootZ s t f (fun _=>1) (n+1) i) =
      ∑ w : Path s t (n+1), Real.exp (-(∑ j, f (w.val j))) := by
  classical
  simp only [rootZ,mul_one]
  rw [Finset.sum_comm]
  let W := fun w : Fin (n+1) → E => Real.exp (-(∑ j, f (w j)))
  have he (w : Fin (n+1) → E) (i : V) :
      rootedEdges s t i w ↔ connectedEdges s t w ∧ s (w 0) = i := by
    unfold rootedEdges
    constructor
    · exact fun ⟨h,h₁⟩ => ⟨h,h₁ 0 rfl⟩
    · intro ⟨h,h₁⟩
      refine ⟨h, ?_⟩
      intro j hj
      have h₀ : j = 0 := Fin.ext hj
      simpa [h₀] using h₁
  have h (w : Fin (n+1) → E) :
      (∑ i : V, if rootedEdges s t i w then W w else 0) =
        if connectedEdges s t w then W w else 0 := by
    simp only [he]
    by_cases hw : connectedEdges s t w
    · simp [hw,Finset.sum_ite_eq]
    · simp [hw]
  change (∑ w, ∑ i : V, if rootedEdges s t i w then W w else 0) = _
  simp_rw [h]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (connectedEdges s t)) (fun i => by simp [connectedEdges]) W
end GibbsFit
