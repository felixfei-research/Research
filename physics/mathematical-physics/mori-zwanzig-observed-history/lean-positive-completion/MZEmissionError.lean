import MZCompressedEmission
import MZCorrectedPairs

open scoped BigOperators
open MZCompletion
namespace MZSample

noncomputable def expected {n d : ℕ} (q : Word n d → ℝ) (z : ObservedCoordinate n d) : ℝ :=
  ∑ w,q w * observeWord z w

theorem within_coordinate {n d : ℕ} (q : Word n d → ℝ) (k : Fin n) (a b : Labels d) :
    expected q (.inr (k,a,b)) = within id q (fun x => indicator x a) (fun x => indicator x b) k /
      ((n-k.val:ℕ):ℝ) := by
  simp only [expected,observeWord,within,id_eq,mul_div_assoc,Finset.sum_div,lowPos,highPos,Nat.add_assoc]

theorem sum_indicator {d : ℕ} (a : Labels d) (f : Labels d → ℝ) :
    ∑ b, indicator a b * f b = f a := by
  simp [indicator,ite_mul]

theorem within_pair_expansion {n d : ℕ} (q : Word n d → ℝ) (k : Fin n)
    (f g : Labels d → ℝ) :
    within id q f g k / ((n-k.val:ℕ):ℝ) =
      ∑ a, ∑ b, expected q (.inr (k,a,b)) * (f a*g b) := by
  simp only [within_coordinate,within,id_eq,div_mul_eq_mul_div,←Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum]
  have sw (a : Labels d) :
      (∑ b, ∑ w : Word n d, ∑ i : Fin (n-k.val),
        (q w * (indicator (w (lowPos k i)) a * indicator (w (highPos k i)) b))*(f a*g b)) =
      ∑ w : Word n d, ∑ b, ∑ i : Fin (n-k.val),
        (q w * (indicator (w (lowPos k i)) a * indicator (w (highPos k i)) b))*(f a*g b) :=
    Finset.sum_comm
  change (∑ w : Word n d, ∑ i : Fin (n-k.val),
      q w * (f (w (lowPos k i))*g (w (highPos k i)))) =
    ∑ a, ∑ b, ∑ w : Word n d, ∑ i : Fin (n-k.val),
      (q w * (indicator (w (lowPos k i)) a * indicator (w (highPos k i)) b))*(f a*g b)
  simp_rw [sw]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have si (a : Labels d) :
      (∑ b, ∑ i : Fin (n-k.val),
        (q w * (indicator (w (lowPos k i)) a * indicator (w (highPos k i)) b))*(f a*g b)) =
      ∑ i : Fin (n-k.val), ∑ b,
        (q w * (indicator (w (lowPos k i)) a * indicator (w (highPos k i)) b))*(f a*g b) :=
    Finset.sum_comm
  simp_rw [si]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hfact (a b : Labels d) :
      q w * (indicator (w (lowPos k i)) a * indicator (w (highPos k i)) b) * (f a*g b) =
      q w * ((indicator (w (lowPos k i)) a * f a) * (indicator (w (highPos k i)) b * g b)) := by ring
  simp_rw [hfact,←Finset.mul_sum,←Finset.sum_mul,sum_indicator]

theorem emissionMean_indicator {n d : ℕ} (Q : Fin (n+1) → Labels d → ℝ) (i : Fin (n+1)) (a : Labels d) :
    emissionMean Q (fun x => indicator x a) i = Q i a := by
  simp [emissionMean,indicator,mul_ite]

theorem expected_soft_corrected {B n d : ℕ} (hB : 0<B) (π : Labels d → ℝ)
    (hπ : ∑ a,π a=1) (samples : Fin B → Word n d) (k : Fin n) (a b : Labels d) :
    expected (softWordLaw (equalWeight B) (corrected π samples)) (.inr (k,a,b)) =
      correctedPair π samples k a b := by
  rw [within_coordinate,softWordLaw_within _ _ (corrected_row hB π hπ samples)]
  simp only [correctedPair,emissionMean_indicator,equalWeight,one_div,←Finset.mul_sum]
  rw [inv_mul_eq_div,div_div]

theorem empirical_phase {B n d : ℕ} (samples : Fin B → Word n d)
    (i : Fin (n+1)) (a : Labels d) :
    empirical B (observeWord (.inl (i,a))) samples = marginal samples i a := rfl

theorem expected_phase {n d : ℕ} (q : Word n d → ℝ) (i : Fin (n+1)) (a : Labels d) :
    expected q (.inl (i,a)) = massAt id q i a := by
  simp [expected,observeWord,massAt,indicator,mul_ite]

theorem coordinate_error {B n d : ℕ} (hB : 0<B) (π : Labels d → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0≤π a) (q : Word n d → ℝ)
    (hq : ∀ i a,massAt id q i a=π a) (samples : Fin B → Word n d)
    {e : ℝ} (good : ∀ z, |empirical B (observeWord z) samples-expected q z|≤e)
    (k : Fin n) (a b : Labels d) :
    |expected (softWordLaw (equalWeight B) (corrected π samples)) (.inr (k,a,b)) -
      expected q (.inr (k,a,b))| ≤ (d+2:ℝ)*e := by
  rw [expected_soft_corrected hB π hπ samples]
  have hm (i : Fin (n+1)) (a : Labels d) : |marginal samples i a-π a|≤e := by
    simpa only [empirical_phase,expected_phase,hq] using good (.inl (i,a))
  have hp := correctedPair_bound hB π hπ hπ0 samples hm k a b
  let x := correctedPair π samples k a b
  let y := empirical B (observeWord (.inr (k,a,b))) samples
  let z := expected q (.inr (k,a,b))
  calc
    |x-z| = |(x-y)+(y-z)| := by congr 1; ring
    _ ≤ |x-y|+|y-z| := abs_add_le _ _
    _ ≤ (d+2:ℝ)*e := by
      change |x-y| ≤ (d+1:ℝ)*e at hp
      have hg : |y-z|≤e := good (.inr (k,a,b))
      linarith

end MZSample

namespace MZSample

theorem l1_pair_weighted {d : ℕ} (π f g : Labels d → ℝ) (p : ℝ) (hp : 0<p)
    (hπ : ∀ a,p≤π a) (hf : ∑ a,π a*f a^2 ≤ 1) (hg : ∑ a,π a*g a^2 ≤ 1) :
    (∑ a,|f a|)*(∑ a,|g a|) ≤ (d+1:ℝ)/p := by
  have sq (u : Labels d → ℝ) (hu : ∑ a,π a*u a^2≤1) :
      (∑ a, |u a|)^2 ≤ (d+1:ℝ)/p := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Labels d))
      (fun _ => (1:ℝ)) (fun a => |u a|)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,sq_abs,Nat.cast_add,Nat.cast_one] at hc
    have hsum : p*(∑ a,u a^2) ≤ 1 := calc
      _ = ∑ a,p*u a^2 := Finset.mul_sum ..
      _ ≤ ∑ a,π a*u a^2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (hπ a) (sq_nonneg _)
      _ ≤ 1 := hu
    apply hc.trans
    apply (le_div_iff₀ hp).mpr
    have h := mul_le_mul_of_nonneg_left hsum (show 0≤(d+1:ℝ) by positivity)
    nlinarith
  have h := sq f hf
  have h' := sq g hg
  nlinarith [sq_nonneg ((∑ a,|f a|)-(∑ a,|g a|))]

theorem lag_error {B n d : ℕ} (hB : 0<B) (π f g : Labels d → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0≤π a) (q : Word n d → ℝ)
    (hq : ∀ i a,massAt id q i a=π a) (samples : Fin B → Word n d)
    {e : ℝ} (he : 0≤e) (good : ∀ z, |empirical B (observeWord z) samples-expected q z|≤e)
    (p : ℝ) (hp : 0<p) (hmin : ∀ a,p≤π a)
    (hf : ∑ a,π a*f a^2 ≤ 1) (hg : ∑ a,π a*g a^2 ≤ 1) (k : ℕ) :
    |finiteInputLag (softWordLaw (equalWeight B) (corrected π samples)) π f g k -
      finiteInputLag q π f g k| ≤ (d+1:ℝ)*(d+2)*e/p := by
  let q₀ := softWordLaw (equalWeight B) (corrected π samples)
  have hn : 0 ≤ (d+1:ℝ)*(d+2)*e/p := by positivity
  by_cases hk0 : k=0
  · simpa [finiteInputLag,hk0] using hn
  by_cases hk : k<n+1
  · let j : Fin n := ⟨k-1,by omega⟩
    have hd : n+1-k=n-j.val := by dsimp [j]; omega
    simp only [finiteInputLag,dif_neg hk0,dif_pos hk,hd]
    change |within id q₀ f g j / ((n-j.val:ℕ):ℝ) -
      within id q f g j / ((n-j.val:ℕ):ℝ)| ≤ _
    rw [within_pair_expansion,within_pair_expansion,←Finset.sum_sub_distrib]
    simp_rw [←Finset.sum_sub_distrib,←sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hside : (∑ a, |∑ b, (expected q₀ (.inr (j,a,b)) -
          expected q (.inr (j,a,b))) * (f a*g b)|) ≤
        (d+2:ℝ)*e*((∑ a,|f a|)*(∑ b,|g b|)) := by
      calc
        _ ≤ ∑ a, ∑ b, |(expected q₀ (.inr (j,a,b)) -
          expected q (.inr (j,a,b))) * (f a*g b)| :=
          Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a, ∑ b, ((d+2:ℝ)*e) * (|f a| * |g b|) := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          rw [abs_mul,abs_mul (f a)]
          exact mul_le_mul_of_nonneg_right (coordinate_error hB π hπ hπ0 q hq samples good j a b)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]; exact Finset.sum_comm
    refine hside.trans ?_
    have h := mul_le_mul_of_nonneg_left (l1_pair_weighted π f g p hp hmin hf hg)
      (show 0≤(d+2:ℝ)*e by positivity)
    convert h using 1 <;> ring
  · simpa [finiteInputLag,hk0,hk] using hn

end MZSample
