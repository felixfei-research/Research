import FA1FLineClockExpectation
open scoped BigOperators
noncomputable section
namespace FA1FLine
variable {A : Type*} [Fintype A]

def appearances (r : List ℤ) : List ℤ→ℕ
  | [] => if r=[] then 1 else 0
  | a::l => match r with
    | [] => 1
    | i::s => appearances r l + if a=i then appearances s l else 0

@[simp] lemma appearances_empty (l : List ℤ) : appearances [] l=1 := by
  cases l <;> simp [appearances]

lemma appearances_ge_one_of_sublist {r l : List ℤ} (h : r.Sublist l) :
    1≤appearances r l := by
  induction h with
  | slnil => simp
  | @cons r l a h ih =>
    cases r with
    | nil => simp
    | cons i s =>
      change 1≤appearances (i::s) l + _
      omega
  | @cons₂ r l a h ih =>
    change 1≤appearances (a::r) l + (if a=a then appearances r l else 0)
    simpa only [if_true] using ih.trans (Nat.le_add_left ..)

theorem word_appearances_expectation_bound (site : A↪ℤ) [Nonempty A] {q : ℝ}
    (hq : 0≤q) (hQ : q≤1) (k : ℕ) (r : List ℤ) :
    wordExpectation site q k (fun l=>(appearances r (l.map Prod.fst):ℝ)) ≤
      (k.choose r.length:ℝ)*((Fintype.card A:ℝ)⁻¹)^r.length := by
  let m : ℝ := (Fintype.card A:ℝ)⁻¹
  have hm : 0≤m := by unfold m; positivity
  induction k generalizing r with
  | zero =>
    cases r <;> simp [wordExpectation,appearances,Nat.choose_zero_succ]
  | succ k ih =>
    cases r with
    | nil => simp [wordExpectation_const]
    | cons i r =>
      let E := wordExpectation site q k (fun l=>(appearances (i::r) (l.map Prod.fst):ℝ))
      let F := wordExpectation site q k (fun l=>(appearances r (l.map Prod.fst):ℝ))
      have FE : 0≤F := by
        exact (show wordExpectation site q k (fun _=>0)=0 from wordExpectation_const site q 0 k) ▸
          wordExpectation_mono site hq hQ k (fun l _=>Nat.cast_nonneg _)
      have HE (a : A × Bool) :
          wordExpectation site q k (fun l=> (appearances (i::r)
            ((eventOf site a::l).map Prod.fst):ℝ)) = E+(if (eventOf site a).1=i then 1 else 0)*F := by
        simp only [List.map_cons,appearances,Nat.cast_add]
        rw [wordExpectation_add]
        by_cases h : (eventOf site a).1=i
        · simp [h,E,F]
        · simp [h,E,F,wordExpectation_const]
      change (∑ a : A × Bool, lineWeight q a * wordExpectation site q k
        (fun l=> (appearances (i::r) ((eventOf site a::l).map Prod.fst):ℝ))) ≤ _
      simp_rw [HE,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,lineWeight_sum,one_mul,←mul_assoc]
      rw [←Finset.sum_mul]
      have H := add_le_add (ih (i::r)) (mul_le_mul_of_nonneg_right
        (lineWeight_sum_matching_site site (q:=q) i) FE)
      refine H.trans ?_
      have K := add_le_add_left (mul_le_mul_of_nonneg_left (ih r) hm) (↑(k.choose (i::r).length)*m^(i::r).length)
      apply K.trans_eq
      simp only [List.length_cons,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      change ↑(k.choose (r.length+1)) * (m^r.length*m) + m*(↑(k.choose r.length)*m^r.length) = _
      ring

lemma choose_factorial_real (k d : ℕ) (h : d≤k) :
    (k.choose d:ℝ)/(k.factorial:ℝ) =
      ((d.factorial:ℝ)*((k-d).factorial:ℝ))⁻¹ := by
  have H := Nat.choose_mul_factorial_mul_factorial h
  push_cast at H
  field_simp
  nlinarith only [show (k.choose d:ℝ)*(d.factorial:ℝ)*((k-d).factorial:ℝ) = (k.factorial:ℝ)
    by exact_mod_cast H]

/-- Exact Poissonized union budget for one specified chronological site sequence. -/
def poissonWordTerm (site : A→ℤ) (q t : ℝ) (F : List Ring→ℝ) (k : ℕ) : ℝ :=
  ((Fintype.card A:ℝ)*t)^k/(k.factorial:ℝ)*wordExpectation site q k F

theorem clock_appearing_sequence_bound_with_summability (site : A↪ℤ) [Nonempty A] {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (r : List ℤ) :
    Summable (poissonWordTerm site q t (fun l=>(appearances r (l.map Prod.fst):ℝ))) ∧
    clockExpectation site q t (fun l=>(appearances r (l.map Prod.fst):ℝ)) ≤
      t^r.length/(r.length.factorial:ℝ) := by
  let d := r.length
  let m : ℝ := Fintype.card A
  have hm : 0<m := by unfold m; exact_mod_cast Fintype.card_pos (α:=A)
  let a (k : ℕ) := (m*t)^k/(k.factorial:ℝ)*
    wordExpectation site q k (fun l=>(appearances r (l.map Prod.fst):ℝ))
  let b (k : ℕ) := if d≤k then (t^d/(d.factorial:ℝ))*((m*t)^(k-d)/((k-d).factorial:ℝ)) else 0
  have hA (k : ℕ) : 0≤a k := by
    apply mul_nonneg (by positivity)
    rw [←wordExpectation_const site q 0 k]
    exact wordExpectation_mono site hq hQ k (fun l _=>Nat.cast_nonneg _)
  have H (k : ℕ) : a k≤b k := by
    unfold a b
    apply (mul_le_mul_of_nonneg_left (word_appearances_expectation_bound site hq hQ k r) (by positivity)).trans_eq
    by_cases HH : d≤k
    · rw [if_pos HH]
      change (m*t)^k/(k.factorial:ℝ)*(↑(k.choose d)*m⁻¹^d)=_
      calc
        _ = (m*t)^k*((k.choose d:ℝ)/(k.factorial:ℝ))*m⁻¹^d := by ring
        _ = _ := by
          rw [choose_factorial_real k d HH]
          have E : (m*t)^k=(m*t)^(k-d)*(m*t)^d := by
            rw [← pow_add,Nat.sub_add_cancel HH]
          have F : (m*t)^d*m⁻¹^d = t^d := by
            rw [← mul_pow]
            congr 1
            field_simp
          rw [E]
          calc
            _ = (m*t)^(k-d)*(1/((d.factorial:ℝ)*((k-d).factorial:ℝ)))*((m*t)^d*m⁻¹^d) := by ring
            _ = _ := by rw [F]; field_simp
    · have EZ : k.choose d=0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge HH)
      simp [d,HH,EZ]
  have hB0 : Summable (fun k : ℕ=>(m*t)^k/(k.factorial:ℝ)) := by
    have H' := NormedSpace.expSeries_summable' (𝕂:=ℝ) (m*t)
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • (m*t)^k) at H'
    simpa only [smul_eq_mul,inv_mul_eq_div] using H'
  have hBK (k : ℕ) : b (k+d)=(t^d/(d.factorial:ℝ))*((m*t)^k/(k.factorial:ℝ)) := by
    simp [b]
  have hB : Summable b := (summable_nat_add_iff d).mp
    ((hB0.mul_left _).congr (fun k=>(hBK k).symm))
  have Hb : ∑' k, b k = (t^d/(d.factorial:ℝ))*Real.exp (m*t) := by
    rw [←hB.sum_add_tsum_nat_add d]
    have E : (∑ k ∈ Finset.range d,b k)=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [b,Nat.not_le_of_lt (Finset.mem_range.mp hk)]
    rw [E,zero_add]
    simp_rw [hBK,tsum_mul_left,←congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) (m*t),
      ← Real.exp_eq_exp_ℝ]
  refine ⟨Summable.of_nonneg_of_le hA H hB,?_⟩
  change Real.exp (-(m*t))*(∑' k,a k)≤_
  refine (mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum H (Summable.of_nonneg_of_le hA H hB) hB)
     (Real.exp_nonneg _)).trans_eq ?_
  rw [Hb,mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem clock_appearing_sequence_bound (site : A↪ℤ) [Nonempty A] {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (r : List ℤ) :
    clockExpectation site q t (fun l=>(appearances r (l.map Prod.fst):ℝ)) ≤
      t^r.length/(r.length.factorial:ℝ) :=
  (clock_appearing_sequence_bound_with_summability site hq hQ ht r).2

#print axioms clock_appearing_sequence_bound
end FA1FLine
