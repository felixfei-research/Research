import FA1FFrontAllTimes
open Filter
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma actualFrontOperator_taylor (m : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ht' : t<1/2) (f : FrontContinuumObs) (hm : prefixObservable m f) (x : State) :
    actualFrontOperator hq hQ ht f x=fullFrontTaylor m q t f x := by
  have H := (front_finite_semigroups_short_time_feller_limit m q t f hq hQ (norm_nonneg f)
    (fun x=>by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x) hm ht ht').1
  have K := (BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto
    (actualFrontOperator hq hQ ht f)
  exact tendsto_nhds_unique (K.comp (actualFrontOperator_tendsto hq hQ ht f)) (H.tendsto_at x)

lemma frontMajorant_quadratic (m k : ℕ) {C t : ℝ} (hC : 0≤C) (ht : 0≤t) (hT : t≤1/4) :
    frontCoefficientMajorant m C t (k+2) ≤ 16*t^2*frontCoefficientMajorant m C (1/4) (k+2) := by
  have H : (2*t)^k ≤ (1/2:ℝ)^k := pow_le_pow_left₀ (mul_nonneg zero_le_two ht) (by linarith) _
  unfold frontCoefficientMajorant
  rw [abs_of_nonneg ht,abs_of_nonneg (by norm_num : 0≤(1/4:ℝ)),pow_add,pow_add]
  have E : (2* (1/4:ℝ))^k=(1/2:ℝ)^k := by norm_num
  rw [E]
  let a : ℝ := C*((m+(k+2)).factorial:ℝ)/((m.factorial:ℝ)*((k+2).factorial:ℝ))
  have ha : 0≤a := by unfold a; positivity
  have HH := mul_le_mul_of_nonneg_right H (show 0≤(2*t)^2*a by positivity)
  have E1 : C*((2*t)^k*(2*t)^2)*↑(m+(k+2)).factorial/(↑m.factorial*↑(k+2).factorial) =
    (2*t)^k*((2*t)^2*a) := by unfold a; ring
  rw [E1]
  apply HH.trans_eq
  unfold a
  ring

/-- The coefficient of t is the literal cylinder generator of the limiting front. -/
theorem actual_front_generator_uniform_expansion (m : ℕ) {q : ℝ}
    (hq : 0≤q) (hQ : q≤1) (f : FrontContinuumObs) (hm : prefixObservable m f) :
    ∃ K : ℝ,0≤K ∧ ∀ (t : ℝ) (ht : 0≤t), t≤1/4 → ∀ x : State,
      |actualFrontOperator hq hQ ht f x-f x-t*frontGenerator m q f x| ≤ K*t^2 := by
  let C := ‖f‖
  let B (k : ℕ) := 16*frontCoefficientMajorant m C (1/4) (k+2)
  have hB : Summable B := ((summable_nat_add_iff 2).2
    (frontMajorant_summable m (norm_nonneg f) (t:=1/4) (by norm_num))).mul_left 16
  let K := ∑' k,B k
  have hK : 0≤K := tsum_nonneg fun k=>mul_nonneg (by norm_num)
    (frontCoefficientMajorant_nonneg m (norm_nonneg f) _)
  refine ⟨K,hK,?_⟩
  intro t ht ht' x
  have Ht : |t|<1/2 := by rw [abs_of_nonneg ht]; linarith
  rw [actualFrontOperator_taylor m hq hQ ht (by linarith) f hm x]
  have H (k : ℕ) : ‖fullFrontTerm m q t f k x‖≤frontCoefficientMajorant m C t k := by
    unfold fullFrontTerm
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤(k.factorial:ℝ))]
    apply (mul_le_mul_of_nonneg_left
      (cylinderPower_factorial_bound q m k f hq hQ (norm_nonneg f)
        (fun y=>by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y) x) (by positivity)).trans_eq
    unfold frontCoefficientMajorant
    ring
  have hS : Summable (fun k=>fullFrontTerm m q t f k x) :=
    (frontMajorant_summable m (norm_nonneg f) Ht).of_norm_bounded H
  let Tail (k : ℕ) := fullFrontTerm m q t f (k+2) x
  have HA : ∀ k,‖Tail k‖≤t^2*B k := fun k=>
    (H _).trans ((frontMajorant_quadratic m k (norm_nonneg f) ht ht').trans_eq (by unfold B; ring))
  have ET : fullFrontTaylor m q t f x = f x+t*frontGenerator m q f x+∑' k,Tail k := by
    unfold fullFrontTaylor
    rw [← hS.sum_add_tsum_nat_add 2]
    congr 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,fullFrontTerm,pow_zero,pow_one,
      Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,one_mul,cylinderPower,Nat.add_zero]
  rw [ET]
  have E : f x+t*frontGenerator m q f x+(∑' k,Tail k)-f x-t*frontGenerator m q f x=(∑' k,Tail k) := by ring
  rw [E,← Real.norm_eq_abs]
  have sN : Summable (fun k=>‖Tail k‖) := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) HA (hB.mul_left (t^2))
  have Hbound := (norm_tsum_le_tsum_norm sN).trans (Summable.tsum_le_tsum HA sN (hB.mul_left (t^2)))
  rw [tsum_mul_left,mul_comm] at Hbound
  exact Hbound

#print axioms actual_front_generator_uniform_expansion
end FA1FFront
