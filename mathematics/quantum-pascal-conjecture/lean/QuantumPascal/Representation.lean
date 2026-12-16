import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-! Raising and lowering operators on fixed-degree polynomials in the weight basis of
the irreducible SL₂ module of highest weight b. -/

noncomputable section
namespace QuantumPascal.Rep

open MvPolynomial
abbrev Poly (b : ℕ) := MvPolynomial (Fin (b+1)) ℚ
abbrev Exp (b : ℕ) := Fin (b+1) →₀ ℕ

def degree {b : ℕ} (m : Exp b) : ℕ := ∑ i, m i

def moment {b : ℕ} (m : Exp b) : ℤ := ∑ i : Fin (b+1), (i.val : ℤ) * (m i : ℤ)

def exponents (b a : ℕ) (d : ℤ) : Set (Exp b) :=
  {m | degree m = a ∧ 2 * moment m - (b:ℤ) * a = d}

def weightSpace (b a : ℕ) (d : ℤ) : Submodule ℚ (Poly b) :=
  restrictSupport ℚ (exponents b a d)

private theorem degree_add {b} (m n : Exp b) : degree (m+n) = degree m + degree n := by
  simp [degree,Finset.sum_add_distrib]
private theorem moment_add {b} (m n : Exp b) : moment (m+n) = moment m + moment n := by
  simp [moment,mul_add,Finset.sum_add_distrib]

private theorem degree_single {b} (i : Fin (b+1)) : degree (Finsupp.single i 1) = 1 := by
  simp [degree,Finsupp.single_apply]
private theorem moment_single {b} (i : Fin (b+1)) : moment (Finsupp.single i 1) = i.val := by
  simp [moment,Finsupp.single_apply, mul_ite, Finset.sum_ite_eq]

private theorem mono_mem {b a d} {m : Exp b} (hm : m ∈ exponents b a d) (r : ℚ) :
    monomial m r ∈ weightSpace b a d := by
  rw [weightSpace, restrictSupport, Finsupp.mem_supported]
  rw [← MvPolynomial.single_eq_monomial]
  exact Set.Subset.trans (Finset.coe_subset.mpr Finsupp.support_single_subset)
    (by simpa using hm)

private def upper {b : ℕ} (i : Fin (b+1)) : Poly b :=
  if h : i.val < b then ((b:ℚ)-i.val) • X ⟨i.val+1, by omega⟩ else 0
private def lower {b : ℕ} (i : Fin (b+1)) : Poly b :=
  if h : 0 < i.val then (i.val:ℚ) • X ⟨i.val-1, by omega⟩ else 0

def raiseOp (b : ℕ) : Derivation ℚ (Poly b) (Poly b) := mkDerivation ℚ upper
def lowerOp (b : ℕ) : Derivation ℚ (Poly b) (Poly b) := mkDerivation ℚ lower
def weightOp (b : ℕ) : Derivation ℚ (Poly b) (Poly b) :=
  mkDerivation ℚ (fun i : Fin (b+1) => (2*(i.val:ℚ)-b) • X i)

private theorem lower_upper {b} (i : Fin (b+1)) :
    lowerOp b (upper i) = (((b:ℚ)-i.val)*(i.val+1)) • X i := by
  unfold upper lowerOp
  split_ifs with h
  · rw [Derivation.map_smul, mkDerivation_X]
    simp only [lower, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel, Fin.eta,
      Nat.cast_add, Nat.cast_one, smul_smul]
  · have hi : i.val = b := by omega
    simp [hi]

private theorem upper_lower {b} (i : Fin (b+1)) :
    raiseOp b (lower i) = ((i.val:ℚ)*((b:ℚ)-i.val+1)) • X i := by
  unfold lower raiseOp
  split_ifs with h
  · rw [Derivation.map_smul, mkDerivation_X]
    have h' : i.val-1 < b := by omega
    simp only [upper, h', dite_true, Nat.sub_add_cancel h, Fin.eta, smul_smul]
    rw [Nat.cast_sub h]
    congr 2
    ring
  · have hi : i.val = 0 := by omega
    simp [hi]

theorem commutator (b : ℕ) : ⁅raiseOp b, lowerOp b⁆ = weightOp b := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [Derivation.commutator_apply]
  change raiseOp b (mkDerivation ℚ _ (X i)) - lowerOp b (mkDerivation ℚ _ (X i)) =
    mkDerivation ℚ _ (X i)
  rw [mkDerivation_X,mkDerivation_X,mkDerivation_X,upper_lower,lower_upper,← sub_smul]
  congr 1
  ring

private theorem move_mem {a b : ℕ} {d : ℤ} {m : Exp b} (hm : m ∈ exponents b a d)
    {i j : Fin (b+1)} (hi : i ∈ m.support) :
    m - Finsupp.single i 1 + Finsupp.single j 1 ∈
      exponents b a (d + 2*((j.val:ℤ)-i.val)) := by
  have h := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
  have deg := congrArg degree h
  have wt := congrArg moment h
  rw [degree_add, degree_single] at deg
  rw [moment_add, moment_single] at wt
  rcases hm with ⟨hd, hw⟩
  change _ = _ ∧ _ = _
  rw [degree_add, moment_add, degree_single, moment_single]
  exact ⟨by omega, by omega⟩

private theorem shift_term {a b : ℕ} {d : ℤ} {m : Exp b} (hm : m ∈ exponents b a d)
    {i j : Fin (b+1)} (hi : i ∈ m.support) (c : ℚ) :
    (monomial (m - Finsupp.single i 1) (m i : ℚ) : Poly b) • (c • X j : Poly b) ∈
      weightSpace b a (d+2*((j.val:ℤ)-i.val)) := by
  rw [smul_eq_mul, mul_smul_comm, X, monomial_mul]
  exact Submodule.smul_mem _ _ (mono_mem (move_mem hm hi) _)

private theorem deriv_mem {a b : ℕ} {d e : ℤ} {g : Fin (b+1) → Poly b}
    (terms : ∀ m ∈ exponents b a d, ∀ i ∈ m.support,
      (monomial (m - Finsupp.single i 1) (m i : ℚ) : Poly b) • g i ∈ weightSpace b a e)
    {p : Poly b} (h : p ∈ weightSpace b a d) : mkDerivation ℚ g p ∈ weightSpace b a e := by
  rw [weightSpace,restrictSupport,Finsupp.supported_eq_span_single] at h
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m,hm,rfl⟩ := hp
    change mkDerivation ℚ g (monomial m 1) ∈ _
    rw [mkDerivation_monomial,one_smul]
    exact Submodule.sum_mem _ (terms m hm)
  | zero => simp
  | add _ _ _ _ hp hq => simpa using Submodule.add_mem _ hp hq
  | smul c _ _ hp => simpa [Derivation.map_smul] using Submodule.smul_mem _ c hp

theorem raise_mem {b a : ℕ} {d : ℤ} {p : Poly b} (hp : p ∈ weightSpace b a d) :
    raiseOp b p ∈ weightSpace b a (d+2) := by
  apply deriv_mem (p := p) _ hp
  intro m hm i hi
  unfold upper
  split_ifs with h
  · convert shift_term hm (j := ⟨i.val+1, by omega⟩) hi ((b:ℚ)-i.val) using 2
    push_cast; ring
  · simp

theorem lower_mem {b a : ℕ} {d : ℤ} {p : Poly b} (hp : p ∈ weightSpace b a d) :
    lowerOp b p ∈ weightSpace b a (d-2) := by
  apply deriv_mem (p := p) _ hp
  intro m hm i hi
  unfold lower
  split_ifs with h
  · convert shift_term hm (j := ⟨i.val-1, by omega⟩) hi (i.val:ℚ) using 2
    rw [Nat.cast_sub h]; push_cast; ring
  · simp


instance finiteExponents (b a : ℕ) (d : ℤ) : Finite (exponents b a d) := by
  let enc (m : exponents b a d) (i : Fin (b+1)) : Fin (a+1) :=
    ⟨m.val i, by
      have h : m.val i ≤ degree m.val :=
        Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hm := m.property.1
      omega⟩
  refine Finite.of_injective enc ?_
  intro m n e
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun e i)

instance finiteWeightSpace (b a : ℕ) (d : ℤ) : Module.Finite ℚ (weightSpace b a d) :=
  Module.Finite.of_basis (basisRestrictSupport ℚ (exponents b a d))

theorem weightOp_apply {b a : ℕ} {d : ℤ} {p : Poly b} (hp : p ∈ weightSpace b a d) :
    weightOp b p = (d:ℚ) • p := by
  rw [weightSpace,restrictSupport,Finsupp.supported_eq_span_single] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m,hm,rfl⟩ := hp
    change weightOp b (monomial m 1) = _
    rw [weightOp, mkDerivation_monomial, one_smul]
    have scalar : (∑ i : Fin (b+1), (2*(i.val:ℚ)-b) * (m i : ℚ)) = d := by
      have e : (∑ i : Fin (b+1), (2*(i.val:ℤ)-b) * (m i : ℤ)) =
          2 * moment m - (b:ℤ) * degree m := by
        unfold moment degree
        push_cast
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hm.1,hm.2] at e
      exact_mod_cast e
    rw [← scalar, Finset.sum_smul, Finsupp.sum_fintype _ _ (by simp)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : m i = 0
    · simp [hi]
    · rw [smul_eq_mul,mul_smul_comm,X,monomial_mul,Finsupp.sub_add_single_one_cancel hi,mul_one]
      change _ = _ • monomial m (1:ℚ)
      simp only [smul_monomial,smul_eq_mul,mul_one]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂,smul_add]
  | smul c _ _ h => simp [Derivation.map_smul,h, smul_comm c (d:ℚ)]

private theorem trivial_below {b a : ℕ} {d : ℤ} {p : Poly b} (h : d < -((b:ℤ)*a))
    (hp : p ∈ weightSpace b a d) : p = 0 := by
  rw [weightSpace,restrictSupport,Finsupp.mem_supported] at hp
  apply Finsupp.ext
  intro m
  by_contra! hn
  have hm := hp (MvPolynomial.mem_support_iff.mpr (show coeff m p ≠ 0 by simpa using hn))
  have hnon : 0 ≤ moment m := by
    apply Finset.sum_nonneg
    intro _ _
    positivity
  have hwt := hm.2
  omega

/-- The raising operator has trivial kernel below the central weight. -/
theorem raise_kernel {b a : ℕ} {d : ℤ} {p : Poly b} (hd : d < 0)
    (hp : p ∈ weightSpace b a d) (hk : raiseOp b p = 0) : p = 0 := by
  let v (n : ℕ) := ((lowerOp b).toLinearMap ^ n) p
  have v0 : v 0 = p := rfl
  have vs (n : ℕ) : v (n+1) = lowerOp b (v n) := by
    simp [v,pow_succ',Module.End.mul_apply]
  have mem (n : ℕ) : v n ∈ weightSpace b a (d - 2*(n:ℤ)) := by
    induction n with
    | zero => simpa [v0] using hp
    | succ n ih =>
      rw [vs]
      convert lower_mem ih using 2
      push_cast; ring
  have formula (n : ℕ) : raiseOp b (v (n+1)) =
      (((n:ℚ)+1)*((d:ℚ)-n)) • v n := by
    have comm (n : ℕ) : raiseOp b (lowerOp b (v n)) =
        ((d:ℚ)-2*n) • v n + lowerOp b (raiseOp b (v n)) := by
      have e := congrArg (fun D : Derivation ℚ (Poly b) (Poly b) => D (v n)) (commutator b)
      change raiseOp b (lowerOp b (v n)) - lowerOp b (raiseOp b (v n)) = weightOp b (v n) at e
      rw [weightOp_apply (mem n)] at e
      push_cast at e
      exact sub_eq_iff_eq_add.mp e
    induction n with
    | zero => rw [vs,comm]; simp [v0,hk]
    | succ n ih =>
      rw [vs (n+1),comm,ih,Derivation.map_smul,← vs,← add_smul]
      push_cast
      congr 1
      ring
  have vanish : v (b*a+1) = 0 := by
    apply trivial_below _ (mem _)
    push_cast
    nlinarith [Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg a)]
  have down (n : ℕ) (h : v n = 0) : p = 0 := by
    induction n with
    | zero => exact h
    | succ n ih =>
      apply ih
      have e := formula n
      rw [h, map_zero, eq_comm, smul_eq_zero] at e
      rcases e with z | z
      · have hdq : (d:ℚ) < 0 := by exact_mod_cast hd
        have hnq : (0:ℚ) ≤ n := Nat.cast_nonneg n
        rcases mul_eq_zero.mp z with hz | hz <;> linarith
      · exact z
  exact down _ vanish

theorem weightSpace_mono (b a : ℕ) (d : ℤ) (hd : d < 0) :
    Module.finrank ℚ (weightSpace b a d) ≤ Module.finrank ℚ (weightSpace b a (d+2)) := by
  let f : weightSpace b a d →ₗ[ℚ] weightSpace b a (d+2) :=
    (raiseOp b).toLinearMap.restrict (fun _ h => raise_mem h)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [LinearMap.ker_eq_bot']
  intro v hv
  apply Subtype.ext
  exact raise_kernel hd v.property (congrArg Subtype.val hv)

end QuantumPascal.Rep
