import MZTheoremSix
import Mathlib.Data.Fin.Rev

open scoped BigOperators Matrix Matrix.Norms.Operator
namespace MZCompletion

def doubleWord {W : Type} {n d : ℕ} (word : W → Word n d) (x : W × Bool) : Word n d :=
  fun i => if x.2 then word x.1 i.rev else word x.1 i

noncomputable def doubleWeight {W : Type} (p : W → ℝ) (x : W × Bool) : ℝ := p x.1 / 2

def reversal {W : Type} {N : ℕ} (x : Hidden (W × Bool) N) : Hidden (W × Bool) N :=
  ((x.1.1,!x.1.2),x.2.rev)

theorem reversal_involutive {W : Type} {N : ℕ} :
    Function.Involutive (@reversal W N) := by
  rintro ⟨⟨w,b⟩,i⟩
  simp [reversal]

theorem reversal_preserves_readout {W : Type} {n d : ℕ} (word : W → Word n d)
    (x : Hidden (W × Bool) (n+1)) :
    doubleWord word (reversal x).1 (reversal x).2 = doubleWord word x.1 x.2 := by
  rcases x with ⟨⟨w,b⟩,i⟩
  cases b <;> simp [doubleWord,reversal]

theorem reversal_preserves_weights {W : Type} {N : ℕ} (p : W → ℝ)
    (x : Hidden (W × Bool) N) :
    phi N (doubleWeight p) (reversal x) = phi N (doubleWeight p) x := rfl

theorem reversal_tick_adjoint {W : Type} [Fintype W] [DecidableEq W] {N : ℕ} (p : W → ℝ)
    (x y : Hidden (W × Bool) N) :
    phi N (doubleWeight p) x * tick N (doubleWeight p) (reversal x) (reversal y) =
      phi N (doubleWeight p) y * tick N (doubleWeight p) y x := by
  rcases x with ⟨⟨u,bu⟩,i⟩
  rcases y with ⟨⟨v,bv⟩,j⟩
  have hi := i.isLt
  have hj := j.isLt
  have hir := i.rev.isLt
  have hjr := j.rev.isLt
  have eri : i.rev.val + i.val = N-1 := by simp [Fin.val_rev]; omega
  have erj : j.rev.val + j.val = N-1 := by simp [Fin.val_rev]; omega
  have hx : i.rev.val+1 < N ↔ i.val ≠ 0 := by omega
  have hy : j.val+1 < N ↔ j.rev.val ≠ 0 := by omega
  have hz : j.rev.val = i.rev.val+1 ↔ i.val = j.val+1 := by omega
  by_cases hu : u=v
  · subst v
    have hlogic :
        (if i.rev.val+1 < N then
           if (!bv)=(!bu) ∧ j.rev.val=i.rev.val+1 then (1:ℝ) else 0
         else if j.rev.val=0 then p u/2 else 0) =
        (if j.val+1 < N then
           if bu=bv ∧ i.val=j.val+1 then 1 else 0
         else if i.val=0 then p u/2 else 0) := by
      simp only [hx,hy,hz]
      have hb : (!bv)=(!bu) ↔ bu=bv := by cases bu <;> cases bv <;> decide
      simp only [hb]
      by_cases h0 : i.val=0
      · rw [if_neg (fun H : i.val ≠ 0 => H h0)]
        by_cases h1 : j.rev.val=0
        · rw [if_pos h1,if_neg (fun H : j.rev.val ≠ 0 => H h1),if_pos h0]
        · rw [if_neg h1,if_pos h1,if_neg (fun H : bu=bv ∧ i.val=j.val+1 => by have := H.2; omega)]
      · rw [if_pos h0]
        by_cases h1 : j.rev.val=0
        · rw [if_neg (fun H : j.rev.val ≠ 0 => H h1),if_neg h0,if_neg (fun H : bu=bv ∧ i.val=j.val+1 => by have := H.2; omega)]
        · rw [if_pos h1]
    simp only [reversal,phi,doubleWeight,tick,MZ.kernel,Prod.mk.injEq,true_and]
    rw [hlogic]
  · have huv : v≠u := Ne.symm hu
    simp only [reversal,phi,doubleWeight,tick,MZ.kernel,Prod.mk.injEq,hu,huv,false_and]
    simp only [hx,hy,if_false]
    by_cases h0 : i.val=0
    · rw [if_neg (fun H : i.val ≠ 0 => H h0)]
      by_cases h1 : j.rev.val=0
      · rw [if_pos h1,if_neg (fun H : j.rev.val ≠ 0 => H h1),if_pos h0]
        ring
      · rw [if_neg h1,if_pos h1]
        simp only [mul_zero]
    · rw [if_pos h0]
      by_cases h1 : j.rev.val=0
      · rw [if_neg (fun H : j.rev.val ≠ 0 => H h1),if_neg h0]
        simp only [mul_zero]
      · rw [if_pos h1]
        simp only [mul_zero]

theorem reversal_generator_adjoint {W : Type} [Fintype W] [DecidableEq W] {N : ℕ}
    (p : W → ℝ) (h : ℝ) (x y : Hidden (W × Bool) N) :
    phi N (doubleWeight p) x *
      rate (tick N (doubleWeight p)) h (reversal x) (reversal y) =
      phi N (doubleWeight p) y * rate (tick N (doubleWeight p)) h y x := by
  have hbase := reversal_tick_adjoint p x y
  have hdiag :
      phi N (doubleWeight p) x *
        (1 : Matrix (Hidden (W × Bool) N) (Hidden (W × Bool) N) ℝ) (reversal x) (reversal y) =
      phi N (doubleWeight p) y *
        (1 : Matrix (Hidden (W × Bool) N) (Hidden (W × Bool) N) ℝ) y x := by
    by_cases hxy : x=y
    · subst y; simp
    · rw [Matrix.one_apply_ne (fun e => hxy (reversal_involutive.injective e)),
        Matrix.one_apply_ne (Ne.symm hxy)]
      simp
  simp only [rate,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  linear_combination h⁻¹*hbase - h⁻¹*hdiag

def flipCoord {n d : ℕ} : Coord n d → Coord n d
  | .inl (i,a) => .inl (i.rev,a)
  | .inr (k,a,b) => .inr (k,b,a)

theorem feature_reversible {n d : ℕ} (π : Fin (d+1) → ℝ) (w : Word n d)
    (z : Coord n d) : feature π (fun i => w i.rev) z = feature π w (flipCoord z) := by
  rcases z with ⟨i,a⟩ | ⟨k,a,b⟩
  · rfl
  · simp only [feature,flipCoord]
    let F (i : Fin (n-k.val)) :=
      mark π b (w ⟨i.val,by have := i.isLt; omega⟩) *
      mark π a (w ⟨i.val+(k.val+1),by have := i.isLt; omega⟩)
    change _ = ∑ i,F i
    rw [← Equiv.sum_comp Fin.revPerm F]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (⟨i.val,by have := i.isLt; omega⟩ : Fin (n+1)).rev =
        ⟨i.rev.val+(k.val+1),by have := i.rev.isLt; omega⟩ := by
      apply Fin.ext
      have := i.isLt
      simp [Fin.val_rev]
      omega
    have h2 : (⟨i.val+(k.val+1),by have := i.isLt; omega⟩ : Fin (n+1)).rev =
        ⟨i.rev.val,by have := i.rev.isLt; omega⟩ := by
      apply Fin.ext
      have := i.isLt
      simp [Fin.val_rev]
      omega
    change _ = F i.rev
    rw [h1,h2]
    dsimp only [F]
    exact mul_comm _ _

theorem centered_mark {d : ℕ} (π : Fin (d+1) → ℝ) (hπ : ∑ a,π a=1) (j : Fin d) :
    Centered π (mark π j) := by
  simp only [Centered,mark,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hπ,one_mul]
  simp [mul_ite]

theorem target_reversible {n d : ℕ} (q : Word n d → ℝ) (π : Fin (d+1) → ℝ)
    (hqsum : ∑ w,q w=1) (hπ : ∑ a,π a=1)
    (hm : ∀ i a,massAt id q i a=π a)
    (hsym : ∀ f g, Centered π f → Centered π g → ∀ k,
      finiteInputLag q π f g k = finiteInputLag q π g f k)
    (z : Coord n d) :
    target q π (flipCoord z) = target q π z := by
  rcases z with ⟨i,a⟩ | ⟨k,a,b⟩
  · have h (j : Fin (n+1)) : target q π (.inl (j,a))=0 := by
      have hh := moment_mark id q π hqsum j a
      simp only [hm,sub_self] at hh
      simpa only [target,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,feature,id_eq] using hh
    simp only [flipCoord,h]
  · let l := k.val+1
    have h₀ : l≠0 := by dsimp [l]; omega
    have hlt : l<n+1 := by have := k.isLt; dsimp [l]; omega
    have hl : (⟨l-1,by have := k.isLt; dsimp [l]; omega⟩ : Fin n) = k := by
      apply Fin.ext
      simp [l]
    have hpos : (0:ℝ) < ((n+1-l : ℕ):ℝ) := by exact_mod_cast (show 0<n+1-l by omega)
    have hh := hsym (mark π b) (mark π a) (centered_mark π hπ b) (centered_mark π hπ a) l
    simp only [finiteInputLag,dif_neg h₀,dif_pos hlt,hl] at hh
    have hw := hh
    field_simp [hpos.ne'] at hw
    simpa only [flipCoord,within_mark,id_eq,target] using hw

theorem double_prob {W : Type} [Fintype W] (p : W → ℝ) :
    (∑ x,doubleWeight p x) = ∑ w,p w := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,doubleWeight]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem double_feature {W : Type} [Fintype W] {n d : ℕ} (word : W → Word n d)
    (p : W → ℝ) (q : Word n d → ℝ) (π : Fin (d+1) → ℝ)
    (hfit : ∑ w,p w • feature π (word w)=target q π)
    (hr : ∀ z,target q π (flipCoord z)=target q π z) :
    (∑ x,doubleWeight p x • feature π (doubleWord word x)) = target q π := by
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Fintype.sum_bool,
    doubleWeight]
  have htrue (x : W) : doubleWord word (x,true) = fun i => word x i.rev := by
    funext i; simp [doubleWord]
  have hfalse (x : W) : doubleWord word (x,false) = word x := by
    funext i; simp [doubleWord]
  simp only [htrue,hfalse,feature_reversible]
  have h (y : Coord n d) : (∑ w,p w*feature π (word w) y)=target q π y := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hfit y
  simp only [div_mul_eq_mul_div,Finset.sum_add_distrib,← Finset.sum_div,h,hr]
  ring

/-- Theorem 6, time-reversal option (P.5), together with the preserved exact
P.2 lag formula and the doubled P.3 bound. The weighted entrywise identities
are the stationary L² adjoint identities; this is not ordinary detailed balance. -/
theorem finite_positive_completion_reversal {n d : ℕ}
    (q : Word n d → ℝ) (π : Fin (d+1) → ℝ) (h : ℝ) (hh : 0<h)
    (hq : ∀ w,0≤q w) (hqsum : ∑ w,q w=1)
    (hπ : ∑ a,π a=1) (hm : ∀ i a,massAt id q i a=π a)
    (hsym : ∀ f g, Centered π f → Centered π g → ∀ k,
      finiteInputLag q π f g k = finiteInputLag q π g f k) :
    ∃ (W : Type) (hfint : Fintype W) (hdec : DecidableEq W) (word : W → Word n d) (p : W → ℝ),
      letI : Fintype W := hfint
      letI : DecidableEq W := hdec
      let w := doubleWord word
      let P := doubleWeight p
      let S := tick (n+1) P
      let G := rate S h
      let T := transition S h
      let H := Hidden (W × Bool) (n+1)
      (∀ x,0<P x) ∧ (∑ x,P x=1) ∧
      Fintype.card H ≤ 2*((n+1)*(1+(n+1)*d+n*d^2)) ∧
      (∀ f : Fin (d+1) → ℝ, expectation (n+1) P (fun s => f (w s.1 s.2)) = ∑ a,π a*f a) ∧
      (∀ i j, i≠j → 0≤G i j) ∧
      (∀ i, ∑ j,G i j=0) ∧
      Continuous T ∧ T 0=1 ∧ (∀ s t,T (s+t)=T s*T t) ∧
      (∀ t x,∑ y,T t x y=1) ∧ (∀ t,0≤t → ∀ x y,0≤T t x y) ∧
      (∀ t,0<t → ∀ x y,0<T t x y) ∧
      (∀ (t : ℝ) (F : H → ℝ), expectation (n+1) P (T t *ᵥ F)=expectation (n+1) P F) ∧
      (∀ f g, Centered π f → Centered π g → ∀ t,
        HasSum (fun k => poissonWeight (t/h) k *
          (if k<n+1 then (1-(k:ℝ)/(n+1:ℝ))*finiteInputLag q π f g k else 0))
          (readoutCorr w P (T t) f g)) ∧
      Function.Involutive (@reversal W (n+1)) ∧
      (∀ x : H, w (reversal x).1 (reversal x).2 = w x.1 x.2) ∧
      (∀ x : H, phi (n+1) P (reversal x) = phi (n+1) P x) ∧
      (∀ x y : H, phi (n+1) P x * S (reversal x) (reversal y) = phi (n+1) P y * S y x) ∧
      (∀ x y : H, phi (n+1) P x * G (reversal x) (reversal y) = phi (n+1) P y * G y x) := by
  classical
  obtain ⟨W,hW,word,p,hbound,hp,hs,hfit⟩ := compressed q π hq hqsum
  letI : Fintype W := hW
  letI : DecidableEq W := Classical.decEq W
  let w := doubleWord word
  let P := doubleWeight p
  have hP (x : W × Bool) : 0<P x := div_pos (hp x.1) (by norm_num)
  have hPs : ∑ x,P x=1 := (double_prob p).trans hs
  have hfeat : (∑ x,P x • feature π (w x)) = target q π :=
    double_feature word p q π hfit (target_reversible q π hqsum hπ hm hsym)
  have hmarg := original_marginals w P q π hPs hqsum hm hfeat
  refine ⟨W,hW,inferInstance,word,p,hP,hPs,?_,readout_marginal w P π hmarg,
    generator_off_diag _ P (fun x => (hP x).le) h hh,generator_rows _ P hPs h,
    transition_continuous _ h,transition_zero _ h,transition_add _ h,
    ctmc_row_sum _ P hPs h, fun t ht => ctmc_nonnegative _ P (fun x => (hP x).le) hh ht,
    fun t ht => ctmc_strict _ P hP hh ht,ctmc_stationary _ P hPs h,?_,
    reversal_involutive,reversal_preserves_readout word,reversal_preserves_weights p,
    reversal_tick_adjoint p,reversal_generator_adjoint p h⟩
  · simp only [Hidden,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    calc
      _ ≤ (1+(n+1)*d+n*d^2)*2*(n+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbound)
      _ = _ := by ring
  · intro f g hf hg t
    exact readoutCorr_poisson w P q π f g hπ hf hg hmarg hfeat h t

#print axioms finite_positive_completion_reversal
end MZCompletion
