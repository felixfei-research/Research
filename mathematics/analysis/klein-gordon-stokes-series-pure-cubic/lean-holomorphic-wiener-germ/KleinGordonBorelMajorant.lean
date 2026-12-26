import KleinGordonBorelExistence

open Finset
open scoped BigOperators
namespace KGActual

theorem fourierL1_nonneg (p : Fourier) : 0≤fourierL1 p := Finset.sum_nonneg (fun _ _=>norm_nonneg _)

theorem fourierL1_zero : fourierL1 (0:Fourier)=0 := by simp [fourierL1]

theorem fourierL1_enlarge (p : Fourier) (s : Finset ℤ) (h : p.support⊆s) : fourierL1 p=∑ n∈s,‖p n‖ := by
  unfold fourierL1
  apply Finset.sum_subset h
  intro n hn hs
  simp [Finsupp.notMem_support_iff.mp hs]

theorem fourierL1_add_le (p q : Fourier) : fourierL1 (p+q)≤fourierL1 p+fourierL1 q := by
  let s := p.support ∪ q.support
  rw [fourierL1_enlarge (p+q) s Finsupp.support_add, fourierL1_enlarge p s Finset.subset_union_left,fourierL1_enlarge q s Finset.subset_union_right,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  exact norm_add_le _ _

theorem fourierL1_sum_le {ι : Type*} (s : Finset ι) (f : ι→Fourier) :
    fourierL1 (∑ i∈s,f i)≤∑ i∈s,fourierL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierL1_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (fourierL1_add_le _ _).trans (add_le_add_left ih _)

theorem fourierL1_single (n : ℤ) (z : ℂ) : fourierL1 (AddMonoidAlgebra.single n z)=‖z‖ := by
  rw [fourierL1_enlarge _ {n} Finsupp.support_single_subset,Finset.sum_singleton]
  simp

theorem fourierL1_mul_le (p q : Fourier) : fourierL1 (p*q)≤fourierL1 p*fourierL1 q := by
  rw [AddMonoidAlgebra.mul_def]
  change fourierL1 (∑ i∈p.support,∑ j∈q.support,AddMonoidAlgebra.single (i+j) (p i*q j)) ≤ _
  calc
    _ ≤ ∑ i∈p.support,fourierL1 (∑ j∈q.support,AddMonoidAlgebra.single (i+j) (p i*q j)) := fourierL1_sum_le _ _
    _ ≤ ∑ i∈p.support,∑ j∈q.support,fourierL1 (AddMonoidAlgebra.single (i+j) (p i*q j)) := Finset.sum_le_sum (fun i hi=>fourierL1_sum_le _ _)
    _ = _ := by
      simp only [fourierL1_single,norm_mul]
      rw [fourierL1,fourierL1,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.mul_sum _ _ _).symm

theorem fourierL1_scalar_mul_le (a : ℂ) (p : Fourier) : fourierL1 (scalarFourier a*p)≤‖a‖*fourierL1 p := by
  refine (fourierL1_mul_le _ _).trans_eq ?_
  rw [scalarFourier,fourierL1_single]

theorem fourierL1_diagonal_le (a : ℤ→ℂ) (p : Fourier) (C : ℝ) (_hC : 0≤C) (ha : ∀ n,‖a n‖≤C) :
    fourierL1 (diagonal a p) ≤ C*fourierL1 p := by
  unfold diagonal
  change fourierL1 (∑ n∈p.support,AddMonoidAlgebra.single n (a n*p n))≤_
  refine (fourierL1_sum_le _ _).trans ?_
  rw [fourierL1,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [fourierL1_single,norm_mul]
  exact mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)

/-- Every beta coefficient in degree m is at most 1/m. This gives a
non-growing coefficient majorant under convolution. -/
theorem beta_weight_bound (m i : ℕ) (hi : i<m) :
    ‖((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)‖ ≤ 1/(m:ℝ) := by
  have hm : 0<m := by omega
  have hs : i+(m-1-i)=m-1 := by omega
  have hd := Nat.factorial_mul_factorial_dvd_factorial_add i (m-1-i)
  rw [hs] at hd
  have hle := Nat.le_of_dvd (Nat.factorial_pos _) hd
  have hler : (i.factorial:ℝ)*((m-1-i).factorial:ℝ) ≤ ((m-1).factorial:ℝ) := by exact_mod_cast hle
  have hfact : (m.factorial:ℝ)=(m:ℝ)*((m-1).factorial:ℝ) := by
    have he : m=m-1+1 := by omega
    conv_lhs => rw [he,Nat.factorial_succ]
    exact_mod_cast congrArg (fun n : ℕ => n*((m-1).factorial)) he.symm
  have he : ((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)=
      ((i.factorial:ℝ)*((m-1-i).factorial:ℝ)/(m.factorial:ℝ):ℝ) := by push_cast;rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hfact]
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hfr : 0<((m-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (m-1)
  apply (div_le_div_iff₀ (mul_pos hmr hfr) hmr).mpr
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hler hmr.le

theorem borelConvolution_L1_le (U V : ℕ→Fourier) (m : ℕ) :
    fourierL1 (borelConvolution U V m) ≤ ∑ i∈Finset.range m,
      ‖((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)‖ * fourierL1 (U i) * fourierL1 (V (m-1-i)) := by
  unfold borelConvolution
  refine (fourierL1_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact (fourierL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right (fourierL1_scalar_mul_le _ _) (fourierL1_nonneg _))

theorem factorial_interior_le (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : i.factorial * j.factorial ≤ (i+j-1).factorial := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i=0
    · subst i; simp
    · rw [Nat.factorial_succ,show i+1+j-1=(i+j-1)+1 by omega,Nat.factorial_succ,Nat.mul_assoc]
      have hh := ih (by omega)
      exact Nat.mul_le_mul (by omega) hh

theorem beta_interior_bound (m i : ℕ) (hi : 0 < i) (hj : i<m-1) :
    ‖((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)‖ ≤ 1/((m:ℝ)*(m-1:ℕ)) := by
  have hm : 2≤m := by omega
  have h := factorial_interior_le i (m-1-i) hi (by omega)
  rw [show i+(m-1-i)-1=m-2 by omega] at h
  have hler : (i.factorial:ℝ)*((m-1-i).factorial:ℝ) ≤ ((m-2).factorial:ℝ) := by exact_mod_cast h
  have hf : (m.factorial:ℝ)=((m:ℝ)*((m-1:ℕ):ℝ))*((m-2).factorial:ℝ) := by
    have he : m=m-2+2 := by omega
    conv_lhs => rw [he,show m-2+2=(m-2+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    have h1 : ((m-2:ℕ):ℝ)+1=((m-1:ℕ):ℝ) := by exact_mod_cast (by omega : m-2+1=m-1)
    have h2 : ((m-1:ℕ):ℝ)+1=(m:ℝ) := by exact_mod_cast (by omega : m-1+1=m)
    rw [h1,h2]
    ring
  have he : ((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)=
      ((i.factorial:ℝ)*((m-1-i).factorial:ℝ)/(m.factorial:ℝ):ℝ) := by push_cast;rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hf]
  have hmr : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hpr : 0<((m-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<m-1)
  have hd := mul_pos hmr hpr
  have hfr : 0<((m-2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (m-2)
  apply (div_le_div_iff₀ (mul_pos hd hfr) hd).mpr
  simpa [mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_right hler hd.le

noncomputable def betaWeight (m i : ℕ) : ℝ := ‖((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)‖

theorem beta_sum_le_one (m : ℕ) : ∑ i∈Finset.range m,betaWeight m i≤1 := by
  by_cases h : m=0
  · simp [h]
  · calc
      _ ≤ ∑ i∈Finset.range m,(1/(m:ℝ)) := Finset.sum_le_sum (fun i hi=>beta_weight_bound m i (Finset.mem_range.mp hi))
      _ = _ := by simp [Finset.sum_const,show (m:ℝ)≠0 by exact_mod_cast h]

/-- The full beta weight sum decays in Taylor degree, not just a uniform
boundedness estimate. This makes a geometric coefficient majorant possible. -/
theorem beta_sum_le_four_div (m : ℕ) (hm : 0<m) : ∑ i∈Finset.range m,betaWeight m i ≤ 4/(m:ℝ) := by
  by_cases h : m=1
  · subst m; norm_num [betaWeight,Finset.sum_range_succ]
  have hm2 : 2≤m := by omega
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hpr : 0<((m-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<m-1)
  rw [show m=m-1+1 by omega,Finset.sum_range_succ]
  rw [show m-1+1=m by omega]
  have he0 := beta_weight_bound m 0 hm
  have he1 := beta_weight_bound m (m-1) (by omega)
  rw [show m-1=m-2+1 by omega,Finset.sum_range_succ']
  rw [show m-2+1=m-1 by omega]
  have hinside : ∑ i∈Finset.range (m-2),betaWeight m (i+1) ≤ (m-2:ℕ)/( (m:ℝ)*((m-1:ℕ):ℝ)) := by
    calc
      _ ≤ ∑ i∈Finset.range (m-2),1/((m:ℝ)*((m-1:ℕ):ℝ)) := Finset.sum_le_sum (fun i hi=>beta_interior_bound m (i+1) (by omega) (by have hidx := Finset.mem_range.mp hi; omega))
      _ = _ := by simp [Finset.sum_const,div_eq_mul_inv]
  have hin : (m-2:ℕ)/( (m:ℝ)*((m-1:ℕ):ℝ)) ≤ 1/(m:ℝ) := by
    apply (div_le_div_iff₀ (mul_pos hmr hpr) hmr).mpr
    have hl : ((m-2:ℕ):ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (by omega : m-2≤m-1)
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hl hmr.le
  change _ + betaWeight m 0 + betaWeight m (m-1) ≤ _
  have h1 : 0≤1/(m:ℝ) := by positivity
  have hc : (∑ i∈Finset.range (m-2),betaWeight m (i+1))≤1/(m:ℝ) := hinside.trans hin
  change betaWeight m 0≤1/(m:ℝ) at he0
  change betaWeight m (m-1)≤1/(m:ℝ) at he1
  have ha := add_le_add (add_le_add hc he0) he1
  refine ha.trans ?_
  rw [show 1/(m:ℝ)+1/(m:ℝ)+1/(m:ℝ)=3/(m:ℝ) by ring]
  exact div_le_div_of_nonneg_right (by norm_num) hmr.le

noncomputable def coeffEnvelope (B R : ℝ) (j m : ℕ) : ℝ := (B/R)^j * R^(m+1)

theorem coeffEnvelope_nonneg (B R : ℝ) (hB : 0≤B) (hR : 0<R) (j m : ℕ) : 0≤coeffEnvelope B R j m := by
  unfold coeffEnvelope; positivity

theorem coeffEnvelope_product (B R : ℝ) (hR : 0<R) (j m i : ℕ) (hi : i<m) :
    (B*R^i)*coeffEnvelope B R j (m-1-i)=coeffEnvelope B R (j+1) m := by
  unfold coeffEnvelope
  have he : i+(m-1-i+1)=m := by omega
  calc
    _ = B*(B/R)^j*(R^i*R^(m-1-i+1)) := by ring
    _ = B*(B/R)^j*R^m := by rw [←pow_add,he]
    _ = _ := by rw [pow_succ (B/R),pow_succ R];field_simp [hR.ne']

theorem borelFold_envelope (U : ℕ→Fourier) (B R : ℝ) (hB : 0≤B) (hR : 0<R)
    (hU : ∀ k,fourierL1 (U k)≤B*R^k) (j m : ℕ) :
    fourierL1 (borelFold U j m)≤coeffEnvelope B R j m := by
  induction j generalizing m with
  | zero => rw [borelFold,fourierL1_zero];exact coeffEnvelope_nonneg B R hB hR _ _
  | succ j ih =>
    by_cases hj : j=0
    · subst j
      rw [borelFold]
      have he : coeffEnvelope B R 1 m=B*R^m := by unfold coeffEnvelope;rw [pow_one,pow_succ];field_simp
      rw [he]
      exact hU m
    · have hfold : borelFold U (j+1) m=borelConvolution U (borelFold U j) m := by cases j <;> simp_all [borelFold]
      rw [hfold]
      refine (borelConvolution_L1_le U (borelFold U j) m).trans ?_
      calc
        _ ≤ ∑ i∈Finset.range m,betaWeight m i*coeffEnvelope B R (j+1) m := by
          apply Finset.sum_le_sum
          intro i hi
          change betaWeight m i*fourierL1 (U i)*fourierL1 (borelFold U j (m-1-i))≤_
          rw [mul_assoc]
          have hβ : 0≤betaWeight m i := norm_nonneg _
          apply mul_le_mul_of_nonneg_left _ hβ
          rw [←coeffEnvelope_product B R hR j m i (Finset.mem_range.mp hi)]
          exact mul_le_mul (hU i) (ih (m-1-i)) (fourierL1_nonneg _) (by positivity)
        _ = (∑ i∈Finset.range m,betaWeight m i)*coeffEnvelope B R (j+1) m := by rw [Finset.sum_mul]
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (beta_sum_le_one m) (coeffEnvelope_nonneg B R hB hR _ _)

theorem borelFold_envelope_decay (U : ℕ→Fourier) (B R : ℝ) (hB : 0≤B) (hR : 0<R)
    (hU : ∀ k,fourierL1 (U k)≤B*R^k) (j m : ℕ) (hj : 2≤j) (hm : 0<m) :
    fourierL1 (borelFold U j m)≤(4/(m:ℝ))*coeffEnvelope B R j m := by
  have he : j=j-1+1 := by omega
  have hfold : borelFold U j m=borelConvolution U (borelFold U (j-1)) m := by
    conv_lhs => rw [he]
    cases h : j-1 with
    | zero => omega
    | succ k => rfl
  rw [hfold]
  refine (borelConvolution_L1_le U (borelFold U (j-1)) m).trans ?_
  calc
    _ ≤ ∑ i∈Finset.range m,betaWeight m i*coeffEnvelope B R j m := by
      apply Finset.sum_le_sum
      intro i hi
      change betaWeight m i*fourierL1 (U i)*fourierL1 (borelFold U (j-1) (m-1-i))≤_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hp := coeffEnvelope_product B R hR (j-1) m i (Finset.mem_range.mp hi)
      rw [show j-1+1=j by omega] at hp
      rw [←hp]
      exact mul_le_mul (hU i) (borelFold_envelope U B R hB hR hU _ _) (fourierL1_nonneg _) (by positivity)
    _ = (∑ i∈Finset.range m,betaWeight m i)*coeffEnvelope B R j m := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (beta_sum_le_four_div m hm) (coeffEnvelope_nonneg B R hB hR _ _)

theorem geometric_sum_le_two (x : ℝ) (hx : 0≤x) (hx1 : x≤1/2) (n : ℕ) : ∑ i∈Finset.range n,x^i≤2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ,pow_zero,←Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right ih hx
    linarith

theorem geometric_tail_three (x : ℝ) (hx : 0≤x) (hx1 : x≤1/2) (n : ℕ) (hn : 3≤n) :
    ∑ j∈Finset.range n,(if 3≤j then x^j else 0) ≤ 2*x^3 := by
  rw [show n=3+(n-3) by omega,Finset.sum_range_add]
  have hbase : ∑ j∈Finset.range 3,(if 3≤j then x^j else 0)=0 := by norm_num [Finset.sum_range_succ]
  rw [hbase,zero_add]
  have heq : (∑ j∈Finset.range (n-3),(if 3≤3+j then x^(3+j) else 0)) =
      x^3*∑ j∈Finset.range (n-3),x^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (by omega),pow_add]
  rw [heq]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (geometric_sum_le_two x hx hx1 (n-3)) (by positivity : 0≤x^3)

/-- Full odd nonlinearity, allowing exponential growth of every coefficient.
The bound is uniform in Taylor degree and uses no finite-power truncation. -/
theorem borelSource_geometric (c : ℕ→ℂ) (U : ℕ→Fourier) (B R C q : ℝ)
    (hB : 0≤B) (hR : 0<R) (hC : 0≤C) (hq : 0≤q) (hsmall : q*B/R≤1/2)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (hU : ∀ k,fourierL1 (U k)≤B*R^k)
    (m : ℕ) (hm : 2≤m) : fourierL1 (borelSource c U m) ≤ (8*C*(q*B)^3/(m:ℝ))*R^(m-2) := by
  have hmr : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hx : 0≤q*B/R := by positivity
  unfold borelSource
  refine (fourierL1_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j∈Finset.range (m+2),(4/(m:ℝ)*C*R^(m+1))*(if 3≤j then (q*B/R)^j else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs with hJ hj3
      · refine (fourierL1_scalar_mul_le _ _).trans ?_
        have hfold := borelFold_envelope_decay U B R hB hR hU j m (by omega) (by omega)
        refine (mul_le_mul (hc j hJ.1 hJ.2) hfold (fourierL1_nonneg _) (by positivity)).trans_eq ?_
        unfold coeffEnvelope
        rw [show q*B/R=q*(B/R) by ring,mul_pow]
        ring
      · omega
      · rw [fourierL1_zero]
        positivity
      · rw [fourierL1_zero,mul_zero]
    _ = (4/(m:ℝ)*C*R^(m+1))*(∑ j∈Finset.range (m+2),(if 3≤j then (q*B/R)^j else 0)) := by rw [Finset.mul_sum]
    _ ≤ (4/(m:ℝ)*C*R^(m+1))*(2*(q*B/R)^3) := mul_le_mul_of_nonneg_left (geometric_tail_three _ hx hsmall _ (by omega)) (by positivity)
    _ = _ := by
      rw [show m+1=(m-2)+3 by omega,pow_add]
      field_simp [hR.ne',hmr.ne']
      ring

theorem fourierL1_neg (p : Fourier) : fourierL1 (-p)=fourierL1 p := by
  unfold fourierL1
  rw [Finsupp.support_neg]
  apply Finset.sum_congr rfl
  intro n hn
  change ‖-p n‖=‖p n‖
  exact norm_neg _

theorem fourierL1_sub_le (p q : Fourier) : fourierL1 (p-q)≤fourierL1 p+fourierL1 q := by
  rw [sub_eq_add_neg]
  exact (fourierL1_add_le _ _).trans_eq (by rw [fourierL1_neg])

theorem fourierL1_apply_le (p : Fourier) (n : ℤ) : ‖p n‖≤fourierL1 p := by
  by_cases hn : n∈p.support
  · exact Finset.single_le_sum (fun r _=>norm_nonneg _) hn
  · rw [Finsupp.notMem_support_iff.mp hn,norm_zero]
    exact fourierL1_nonneg _

theorem noncentral_multiplier_norm (n : ℤ) : ‖if n=1 ∨ n= -1 then (0:ℂ) else 1/((n:ℂ)^2-1)‖≤1 := by
  split_ifs with h
  · simp
  have hab : 1≤‖((n:ℂ)^2-1)‖ := by
    have he : (n:ℂ)^2-1=(((n:ℝ)^2-1):ℝ) := by push_cast;rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    by_cases hn : n=0
    · subst n;norm_num
    · have hcases : n≤ -2 ∨ 2≤n := by omega
      rcases hcases with hl|hr
      · have hl' : (n:ℝ)≤ -2 := by exact_mod_cast hl
        exact (by nlinarith [sq_nonneg ((n:ℝ)+2)] : 1≤(n:ℝ)^2-1).trans (le_abs_self _)
      · have hr' : 2≤(n:ℝ) := by exact_mod_cast hr
        exact (by nlinarith [sq_nonneg ((n:ℝ)-2)] : 1≤(n:ℝ)^2-1).trans (le_abs_self _)
  rw [norm_div,norm_one]
  exact (div_le_iff₀ (by linarith : 0<‖((n:ℂ)^2-1)‖)).mpr (by linarith)

theorem fourierL1_noncentral_le (p : Fourier) : fourierL1 (noncentral p)≤fourierL1 p := by
  unfold noncentral
  simpa only [one_mul] using fourierL1_diagonal_le _ p 1 (by norm_num) noncentral_multiplier_norm

theorem central_denom_norm_lower (m : ℕ) (hm : 2≤m) : (1/2:ℝ)≤‖1-6/(((m:ℂ)+1)*((m:ℂ)+2))‖ := by
  have he : (1-6/(((m:ℂ)+1)*((m:ℂ)+2)))=((1-6/(((m:ℝ)+1)*((m:ℝ)+2))):ℝ) := by push_cast;rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  have hmr : 2≤(m:ℝ) := by exact_mod_cast hm
  have hden : 12≤((m:ℝ)+1)*((m:ℝ)+2) := by nlinarith [sq_nonneg ((m:ℝ)-2)]
  have hf : (6:ℝ)/(((m:ℝ)+1)*((m:ℝ)+2))≤1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  exact (by linarith : (1/2:ℝ)≤1-6/(((m:ℝ)+1)*((m:ℝ)+2))).trans (le_abs_self _)

theorem fourierL1_central_bound (z : ℂ) : fourierL1 (central z)≤2*‖z‖ := by
  unfold central
  refine (fourierL1_add_le _ _).trans_eq ?_
  rw [fourierL1_single,fourierL1_single,norm_neg]
  ring

theorem fourierL1_centralStep_le (c : ℕ→ℂ) (U : ℕ→Fourier) (m : ℕ) (hm : 2≤m) :
    fourierL1 (central (centralStep c U m)) ≤4*fourierL1 (borelSource c (highExtension c U m) (m+2)) := by
  refine (fourierL1_central_bound _).trans ?_
  unfold centralStep
  rw [norm_div]
  have hd := central_denom_norm_lower m hm
  have hp : 0<‖1-6/(((m:ℂ)+1)*((m:ℂ)+2))‖ := by linarith
  have hn := fourierL1_apply_le (borelSource c (highExtension c U m) (m+2)) 1
  have hL := fourierL1_nonneg (borelSource c (highExtension c U m) (m+2))
  have hfirst : ‖borelSource c (highExtension c U m) (m+2) 1‖/‖1-6/(((m:ℂ)+1)*((m:ℂ)+2))‖ ≤
      2*fourierL1 (borelSource c (highExtension c U m) (m+2)) := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hd)]
  linarith

end KGActual

#print axioms KGActual.beta_sum_le_four_div
#print axioms KGActual.borelSource_geometric
#print axioms KGActual.fourierL1_centralStep_le
