import LyonsTensorWord
noncomputable section
namespace LyonsTransport
open Set Filter
open scoped BigOperators
variable {A α β : Type*}

theorem paint_length (w : List A) : (paint w).length=2^w.length := by
  induction w with
  | nil => simp [paint]
  | cons a w ih => simp [paint,ih,pow_succ]; omega

theorem degree_word_fibers {V : Type*} [NormedAddCommGroup V] (g : List A→V) (n : ℕ) [Fintype A] :
    (∑' w : {w : List A // w.length=n},g w.val) =
      ∑ w : Fin n→A,g (List.ofFn w) := by
  let EQ : (Fin n→A) ≃ {w : List A // w.length=n} :=
    Equiv.ofBijective (fun w => ⟨List.ofFn w,by simp⟩) (by
      constructor
      · intro w v eq
        exact List.ofFn_injective (congrArg Subtype.val eq)
      · rintro ⟨w,hw⟩
        subst n
        exact ⟨fun i => w[i.val],Subtype.ext (by simp)⟩)
  rw [← EQ.tsum_eq,tsum_fintype]
  rfl

theorem fiber_list_tsum {V : Type*} [NormedAddCommGroup V] (map : α→β)
    (l : List α) (y : β) (hl : l.Nodup) (hmem : ∀ x, x∈l ↔ map x=y)
    (f : α→V) : (∑' x : map ⁻¹' {y}, f x.val) = (l.map f).sum := by
  classical
  let E : (map ⁻¹' {y}) ≃ ↥l.toFinset :=
    Equiv.subtypeEquivRight (fun x => (hmem x).symm.trans List.mem_toFinset.symm)
  rw [← E.symm.tsum_eq,tsum_fintype]
  change ∑ x : ↥l.toFinset, f x.val = _
  rw [Finset.sum_coe_sort]
  have HS (l : List α) (hl : l.Nodup) : ∑ x ∈ l.toFinset,f x = (l.map f).sum := by
    induction l with
    | nil => simp
    | cons a l IH =>
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using (List.nodup_cons.mp hl).1),
        IH (List.nodup_cons.mp hl).2]
      rfl
  exact HS l hl

theorem summable_word_majorant {d : ℕ} (q : List (Fin d)→ℝ) (hq : entireWords q)
    (K : ℝ) (hK : 0≤K) : Summable (fun w : List (Fin d) => ‖q w‖*K^w.length) := by
  let f := fun w : List (Fin d) => ‖q w‖*K^w.length
  let s := fun n : ℕ => {w : List (Fin d) | w.length=n}
  have H : ∀ w : List (Fin d), ∃! j, w∈s j := by
    intro w
    exact ⟨w.length,rfl,fun j hj => hj.symm⟩
  apply (summable_partition (f:=f) (fun w => by unfold f; positivity) H).mpr
  constructor
  · intro n
    have h : Finite (s n) := by
      apply Finite.of_surjective (fun w : Fin n→Fin d => (⟨List.ofFn w,by simp [s]⟩ : s n))
      rintro ⟨w,hw⟩
      change w.length=n at hw
      subst n
      exact ⟨fun i => w[i.val],Subtype.ext (by simp)⟩
    letI := Fintype.ofFinite (s n)
    exact summable_of_finite_support (Set.toFinite _)
  · have hs (n : ℕ) : (∑' w : s n, f w.val) =
        (∑ w : Fin n→Fin d, ‖q (List.ofFn w)‖)*K^n := by
      rw [show (∑' w : s n, f w.val) = ∑ w : Fin n→Fin d,f (List.ofFn w) from degree_word_fibers f n]
      simp [f,Finset.sum_mul]
    simp_rw [hs]
    exact hq K hK

theorem summable_colored_majorant {d : ℕ} (q : List (Fin d)→ℝ) (hq : entireWords q)
    (K : ℝ) (hK : 0≤K) :
    Summable (fun w : List ((Fin d)⊕(Fin d)) => ‖q (eraseColor w)‖*K^(eraseColor w).length) := by
  let f := fun w : List ((Fin d)⊕(Fin d)) => ‖q (eraseColor w)‖*K^(eraseColor w).length
  let s := fun w : List (Fin d) => eraseColor ⁻¹' {w}
  have H : ∀ x : List ((Fin d)⊕(Fin d)), ∃! y, x∈s y :=
    fun x => ⟨eraseColor x,rfl,fun j hj => hj.symm⟩
  apply (summable_partition (f:=f) (fun w => by unfold f; positivity) H).mpr
  constructor
  · intro w
    classical
    let E : s w ≃ ↥(paint w).toFinset :=
      Equiv.subtypeEquivRight (fun x => (paint_mem_iff w x).symm.trans List.mem_toFinset.symm)
    letI := Fintype.ofEquiv _ E.symm
    exact summable_of_finite_support (Set.toFinite _)
  · have H (w : List (Fin d)) : (∑' x : s w, f x.val) = ‖q w‖*(2*K)^w.length := by
      rw [fiber_list_tsum eraseColor (paint w) w (paint_nodup w) (paint_mem_iff w) f]
      have HF (x : List ((Fin d)⊕(Fin d))) (hx : x∈paint w) : f x = ‖q w‖*K^w.length := by
        unfold f
        rw [(paint_mem_iff w x).mp hx]
      rw [List.map_congr_left HF]
      change (List.map (Function.const _ _) (paint w)).sum = _
      rw [List.map_const,List.sum_replicate,paint_length,nsmul_eq_mul,mul_pow]
      push_cast
      ring
    simp_rw [H]
    exact summable_word_majorant q hq (2*K) (by positivity)

#print axioms summable_colored_majorant
end LyonsTransport
