import ThreeQubitStrictPPT24
import Mathlib.Tactic

set_option maxErrors 12

namespace ChenDokovic

open Filter
open scoped BigOperators Topology Matrix ComplexOrder

set_option maxHeartbeats 1800000

noncomputable section

abbrev CutPair := Bool × Bool
abbrev CutBits := Bool × CutPair

def cutRankOne {I : Type*} (u : I → ℂ) : Matrix I I ℂ :=
  fun x y => u x * star (u y)

/-- The physical unnormalized 2 by 4 separable cone for the cut whose
standalone qubit is `σ 0`. The other two qubits may be entangled with
one another; only product across this cut is imposed. -/
inductive qFixedCutCone (σ : Equiv.Perm (Fin 3)) : Matrix QPlane24 QPlane24 ℂ → Prop
  | zero : qFixedCutCone σ 0
  | add {A B} : qFixedCutCone σ A → qFixedCutCone σ B → qFixedCutCone σ (A+B)
  | scale {A} (r : ℝ) : 0 ≤ r → qFixedCutCone σ A → qFixedCutCone σ ((r:ℂ) • A)
  | product (u : Bool → ℂ) (v : CutPair → ℂ) :
      qFixedCutCone σ (cutRankOne (fun x => u (x (σ 0)) * v (x (σ 1),x (σ 2))))

def qCutDecode (σ : Equiv.Perm (Fin 3)) (b : CutBits) : QPlane24 :=
  fun i => (![b.1,b.2.1,b.2.2] : Fin 3 → Bool) (σ.symm i)

lemma qCutDecode_apply (σ : Equiv.Perm (Fin 3)) (b : CutBits) (i : Fin 3) :
    qCutDecode σ b (σ i) = (![b.1,b.2.1,b.2.2] : Fin 3 → Bool) i := by
  simp [qCutDecode]

def qCutEncode (σ : Equiv.Perm (Fin 3)) (x : QPlane24) : CutBits :=
  (x (σ 0),x (σ 1),x (σ 2))

lemma qCutDecode_encode (σ : Equiv.Perm (Fin 3)) (x : QPlane24) :
    qCutDecode σ (qCutEncode σ x) = x := by
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [qCutDecode_apply]
  fin_cases j <;> rfl

lemma qCutEncode_decode (σ : Equiv.Perm (Fin 3)) (b : CutBits) :
    qCutEncode σ (qCutDecode σ b) = b := by
  rcases b with ⟨a,b,c⟩
  simp [qCutEncode,qCutDecode_apply]

def cutAsMatrix (σ : Equiv.Perm (Fin 3)) (A : Matrix CutBits CutBits ℂ) :
    Matrix QPlane24 QPlane24 ℂ :=
  fun x y => A (qCutEncode σ x) (qCutEncode σ y)

lemma cutAsMatrix_add (σ : Equiv.Perm (Fin 3)) (A B : Matrix CutBits CutBits ℂ) :
    cutAsMatrix σ (A+B) = cutAsMatrix σ A + cutAsMatrix σ B := rfl

lemma cutAsMatrix_smul (σ : Equiv.Perm (Fin 3)) (r : ℂ) (A : Matrix CutBits CutBits ℂ) :
    cutAsMatrix σ (r • A) = r • cutAsMatrix σ A := rfl

def cutBlock (m : Bool) (a b : ℝ) : Matrix CutBits CutBits ℂ :=
  fun x y => if Bool.xor x.2.1 x.2.2 = m ∧ Bool.xor y.2.1 y.2.2 = m then
    if x = y then 1
    else if y = (!x.1,!x.2.1,!x.2.2) then (if x.1=x.2.1 then (a:ℂ) else (b:ℂ))
    else 0
  else 0

def cutAxis (u : ℂ) : Bool → ℂ := fun b => if b then u else 1

def cutBlockAxis (m : Bool) (v : ℂ) : CutPair → ℂ :=
  fun b => if Bool.xor b.1 b.2=m then cutAxis v b.1 else 0

def cutCorner (m : Bool) (u v : ℂ) : Matrix CutBits CutBits ℂ :=
  ((1/2:ℂ) •
    (cutRankOne (fun x => cutAxis u x.1 * cutBlockAxis m v x.2) +
      cutRankOne (fun x => cutAxis (-u) x.1 * cutBlockAxis m (-v) x.2)))

lemma cutCorner_mem (σ : Equiv.Perm (Fin 3)) (m : Bool) (u v : ℂ) :
    qFixedCutCone σ (cutAsMatrix σ (cutCorner m u v)) := by
  rw [cutCorner,cutAsMatrix_smul,cutAsMatrix_add]
  have hh : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; rfl
  rw [hh]
  exact .scale (1/2) (by norm_num)
    (.add (.product (cutAxis u) (cutBlockAxis m v))
      (.product (cutAxis (-u)) (cutBlockAxis m (-v))))

lemma cutBlock_pp (m : Bool) : cutBlock m 1 1 = cutCorner m 1 1 := by
  apply Matrix.ext
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases m <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [cutBlock,cutCorner,cutRankOne,cutAxis,cutBlockAxis,Matrix.smul_apply,Complex.star_def]

lemma cutBlock_nn (m : Bool) : cutBlock m (-1) (-1) = cutCorner m 1 (-1) := by
  apply Matrix.ext
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases m <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [cutBlock,cutCorner,cutRankOne,cutAxis,cutBlockAxis,Matrix.smul_apply,Complex.star_def]

lemma cutBlock_np (m : Bool) : cutBlock m (-1) 1 = cutCorner m Complex.I Complex.I := by
  apply Matrix.ext
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases m <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [cutBlock,cutCorner,cutRankOne,cutAxis,cutBlockAxis,Matrix.smul_apply,
      Complex.star_def,Complex.I_mul_I,Complex.conj_I]

lemma cutBlock_pn (m : Bool) : cutBlock m 1 (-1) = cutCorner m Complex.I (-Complex.I) := by
  apply Matrix.ext
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases m <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [cutBlock,cutCorner,cutRankOne,cutAxis,cutBlockAxis,Matrix.smul_apply,
      Complex.star_def,Complex.I_mul_I,Complex.conj_I]


def cutWeight (a b : ℝ) : ℝ := ((1+a)*(1+b))/4

lemma cutBlock_mix (m : Bool) (a b : ℝ) :
    cutBlock m a b =
      (cutWeight a b : ℂ) • cutBlock m 1 1 +
      (cutWeight (-a) (-b) : ℂ) • cutBlock m (-1) (-1) +
      (cutWeight (-a) b : ℂ) • cutBlock m (-1) 1 +
      (cutWeight a (-b) : ℂ) • cutBlock m 1 (-1) := by
  ext x y
  by_cases h : Bool.xor x.2.1 x.2.2 = m ∧ Bool.xor y.2.1 y.2.2 = m
  · by_cases hd : x=y
    · simp only [cutBlock, if_pos h, if_pos hd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cutWeight]
      push_cast
      ring
    by_cases hc : y = (!x.1,!x.2.1,!x.2.2)
    · by_cases hb : x.1=x.2.1
      · simp only [cutBlock,if_pos h,if_neg hd,if_pos hc,if_pos hb,Matrix.add_apply,
          Matrix.smul_apply,smul_eq_mul,cutWeight]
        push_cast
        ring
      · simp only [cutBlock,if_pos h,if_neg hd,if_pos hc,if_neg hb,Matrix.add_apply,
          Matrix.smul_apply,smul_eq_mul,cutWeight]
        push_cast
        ring
    · simp [cutBlock,h,hd,hc,Matrix.smul_apply]
  · simp [cutBlock,h,Matrix.smul_apply]

lemma cutBlock_mem (σ : Equiv.Perm (Fin 3)) (m : Bool) (a b : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : qFixedCutCone σ (cutAsMatrix σ (cutBlock m a b)) := by
  have h1 : 0 ≤ 1+a := by linarith [(abs_le.mp ha).1]
  have h2 : 0 ≤ 1-a := by linarith [(abs_le.mp ha).2]
  have h3 : 0 ≤ 1+b := by linarith [(abs_le.mp hb).1]
  have h4 : 0 ≤ 1-b := by linarith [(abs_le.mp hb).2]
  rw [cutBlock_mix,cutBlock_pp,cutBlock_nn,cutBlock_np,cutBlock_pn]
  simp only [cutAsMatrix_add,cutAsMatrix_smul]
  apply qFixedCutCone.add
  · apply qFixedCutCone.add
    · apply qFixedCutCone.add
      · exact .scale _ (by unfold cutWeight; positivity) (cutCorner_mem _ _ _ _)
      · exact .scale _ (by unfold cutWeight; simp only [← sub_eq_add_neg]; positivity) (cutCorner_mem _ _ _ _)
    · exact .scale _ (by unfold cutWeight; simp only [← sub_eq_add_neg]; positivity) (cutCorner_mem _ _ _ _)
  · exact .scale _ (by unfold cutWeight; simp only [← sub_eq_add_neg]; positivity) (cutCorner_mem _ _ _ _)

def negateCutBits (x : CutBits) : CutBits := (!x.1,!x.2.1,!x.2.2)

lemma qCutDecode_negate (σ : Equiv.Perm (Fin 3)) (x : CutBits) :
    qCutDecode σ (negateCutBits x) = qComplement24 (qCutDecode σ x) := by
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  simp only [qComplement24,qCutDecode_apply]
  fin_cases j <;> rfl

lemma qCutDecode_injective (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (qCutDecode σ) := (show Function.LeftInverse (qCutEncode σ) (qCutDecode σ) from qCutEncode_decode σ).injective

def cutAc (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℝ) (m : Bool) :=
  c (qPairIndex24 (qCutDecode σ (false,false,m)))

def cutBc (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℝ) (m : Bool) :=
  c (qPairIndex24 (qCutDecode σ (false,true,!m)))

lemma cutCoeff (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℝ) (x : CutBits) :
    (if x.1=x.2.1 then cutAc σ c (Bool.xor x.2.1 x.2.2)
     else cutBc σ c (Bool.xor x.2.1 x.2.2)) = c (qPairIndex24 (qCutDecode σ x)) := by
  rcases x with ⟨a,b,c₀⟩
  cases a <;> cases b <;> cases c₀ <;> simp [cutAc,cutBc]
  all_goals
    rw [← qPairIndex24_complement (qCutDecode σ (true,_,_)),← qCutDecode_negate]
    rfl

lemma qXState_fixed_cut_decomposition (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℝ) :
    qXState24 c = (1/8:ℂ) •
      (cutAsMatrix σ (cutBlock false (cutAc σ c false) (cutBc σ c false)) +
       cutAsMatrix σ (cutBlock true (cutAc σ c true) (cutBc σ c true))) := by
  ext x y
  obtain ⟨u,rfl⟩ := Function.LeftInverse.surjective (qCutDecode_encode σ) x
  obtain ⟨v,rfl⟩ := Function.LeftInverse.surjective (qCutDecode_encode σ) y
  simp only [qXState24, Matrix.smul_apply, Matrix.add_apply, cutAsMatrix,
    qCutEncode_decode, smul_eq_mul]
  have hdiag : qCutDecode σ u = qCutDecode σ v ↔ u=v := (qCutDecode_injective σ).eq_iff
  have hanti : qCutDecode σ v = qComplement24 (qCutDecode σ u) ↔ v = negateCutBits u := by
    rw [← qCutDecode_negate]
    exact (qCutDecode_injective σ).eq_iff
  simp only [hdiag,hanti]
  by_cases h : u=v
  · subst v
    simp only [cutBlock,and_self]
    cases Bool.xor u.2.1 u.2.2 <;> simp
  by_cases h' : v=negateCutBits u
  · subst v
    have hnot : ¬u = (!u.1,!u.2.1,!u.2.2) := h
    have hc := cutCoeff σ c u
    rcases u with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> simp [cutBlock,negateCutBits] at hc ⊢ <;> rw [hc]
  · have hnot : ¬v = (!u.1,!u.2.1,!u.2.2) := h'
    simp [cutBlock,h,h',hnot]

theorem qXState_all_fixed_cuts24 (c : Fin 4 → ℝ) (hc : ∀ j, |c j| ≤ 1) :
    ∀ σ : Equiv.Perm (Fin 3), qFixedCutCone σ (qXState24 c) := by
  intro σ
  rw [qXState_fixed_cut_decomposition]
  have hh : (1/8:ℂ) = ((1/8:ℝ):ℂ) := by push_cast; rfl
  rw [hh]
  exact .scale (1/8:ℝ) (by norm_num)
    (.add (cutBlock_mem σ false _ _ (hc _) (hc _)) (cutBlock_mem σ true _ _ (hc _) (hc _)))

def HasFiniteThreeQubitAllCutStrictPPTTests24 : Prop :=
  ∃ (N : ℕ) (ps : Fin N → MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ),
    ∀ (M : Matrix QPlane24 QPlane24 ℂ), M.trace=1 → M.PosDef →
      (∀ S : Finset (Fin 3), (qPartialTranspose24 S M).PosDef) →
      (∀ σ : Equiv.Perm (Fin 3), qFixedCutCone σ M) →
      (M ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) ↔
        ∀ j, 0 ≤ MvPolynomial.eval (multiEntryCoord24 M) (ps j))

theorem noFiniteWeakPolynomialConjunction_threeQubitAllCutStrictPPT24 :
    ¬ HasFiniteThreeQubitAllCutStrictPPTTests24 := by
  rintro ⟨N,ps,hP⟩
  let f (j : Fin N) (u t : ℝ) : ℝ :=
    MvPolynomial.eval (multiEntryCoord24 (qPlaneState24 (cdArcA24 u) (cdArcB24 u+t))) (ps j)
  have htest (u t : ℝ) (ha : |cdArcA24 u| < 1) (hb : |cdArcB24 u+t| < 1) :
      qPlaneState24 (cdArcA24 u) (cdArcB24 u+t) ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool)
        ↔ ∀ j, 0 ≤ f j u t := by
    have hp := qPlaneState24_strictPPT (cdArcA24 u) (cdArcB24 u+t) ha hb
    apply hP _ (qXState24_trace _) hp.1 hp.2
    apply qXState_all_fixed_cuts24
    intro j
    fin_cases j
    · exact ha.le
    · exact ha.le
    · exact hb.le
    · norm_num
  -- Combine the paper's rational arc with its exact matrix-entry test map.
  apply cdNoFiniteOnArc24 f (fun j => cdArcRat_actual24 (ps j))
  · intro u hu
    have ha : |cdArcA24 u| < 1 := by
      have hu0 := hu.1
      have ha0 : 0 ≤ cdArcA24 u := by unfold cdArcA24; positivity
      rw [abs_of_nonneg ha0]
      exact (sq_lt_sq₀ ha0 zero_le_one).1
        (by simpa using cdArcA24_sq_lt_one u hu0 (by linarith [hu.2]))
    have hb : |cdArcB24 u| < 1 := abs_lt.mpr <| by
      have hh := cdArcB24_pos u hu.1 (by linarith [hu.2])
      exact ⟨by linarith,cdArcB24_small_lt_one u hu⟩
    have hneigh : ∀ᶠ t : ℝ in 𝓝 0, |cdArcB24 u+t| < 1 := by
      have hc : Continuous (fun t : ℝ => |cdArcB24 u+t|) :=
        (continuous_const.add continuous_id).abs
      exact hc.continuousAt.eventually_lt (g := fun _ : ℝ => (1:ℝ)) continuousAt_const (by simpa using hb)
    filter_upwards [cdPlane_arc_left24 u hu,hneigh] with t ht ht'
    exact (htest _ _ ha ht').1 ht
  · intro u hu
    have h0 : 0 < u := by linarith [hu.1]
    have h1 : u < 1 := by linarith [hu.2]
    have ha : |cdArcA24 u| < 1 := by
      have ha0 : 0 ≤ cdArcA24 u := by unfold cdArcA24; positivity
      rw [abs_of_nonneg ha0]
      exact (sq_lt_sq₀ ha0 zero_le_one).1 (by simpa using cdArcA24_sq_lt_one u h0 h1)
    have hb0 : 0 < cdArcB24 u := cdArcB24_pos u h0 h1
    have hb' := cdArcB24_lt_one_of_off_center u h0 h1 (cdArcA24_large u hu).ne'
    have hb : |cdArcB24 u| < 1 := by rwa [abs_of_pos hb0]
    have hneigh : ∀ᶠ t : ℝ in 𝓝 0, |cdArcB24 u+t| < 1 := by
      have hc : Continuous (fun t : ℝ => |cdArcB24 u+t|) :=
        (continuous_const.add continuous_id).abs
      exact hc.continuousAt.eventually_lt (g := fun _ : ℝ => (1:ℝ)) continuousAt_const (by simpa using hb)
    filter_upwards [cdPlane_arc_right24 u hu,hneigh] with t ht hp hne
    exact (htest u t ha hp).symm.trans (ht hne)


/-- Every qubit is the singleton side of a cut represented above. -/
theorem qFixedCut_every_singleton24 (c : Fin 4 → ℝ) (hc : ∀ j, |c j| ≤ 1)
    (k : Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = k ∧ qFixedCutCone σ (qXState24 c) :=
  ⟨Equiv.swap 0 k,Equiv.swap_apply_left _ _,qXState_all_fixed_cuts24 c hc _⟩

end
end ChenDokovic

