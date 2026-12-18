import FA1FProductCylinderProjection
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine

lemma lineLimit_smul_actual {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (a : ℝ) (f : LayoutObs) : lineLimit q t (a • f)=a • lineLimit q t f := by
  apply tendsto_nhds_unique (lineLimit_tendsto hq hQ ht _)
  simpa only [lineBoxOperator,map_smul] using (lineLimit_tendsto hq hQ ht f).const_smul a

lemma lineLimit_sum_actual {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {B : Type*} (S : Finset B) (f : B→LayoutObs) :
    lineLimit q t (∑ b∈S,f b)=∑ b∈S,lineLimit q t (f b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lineLimit_const' hq hQ ht 0
  | insert b S h ih => simp only [Finset.sum_insert h,lineLimit_add' hq hQ ht,ih]

lemma lineLimit_abs_actual {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (f : LayoutObs) (x : Layout) :
    |lineLimit q t f x|≤‖f‖ := by
  have L := lineLimit_test_mono hq hQ ht (BoundedContinuousFunction.const Layout (-‖f‖)) f
    (fun y=> (abs_le.mp (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)).1) x
  have U := lineLimit_test_mono hq hQ ht f (BoundedContinuousFunction.const Layout ‖f‖)
    (fun y=> (abs_le.mp (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)).2) x
  rw [lineLimit_const' hq hQ ht] at L U
  exact abs_le.mpr ⟨L,U⟩

lemma finiteBernCylinderMean_abs {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (K : Finset ℤ) (f : LayoutObs) : |finiteBernCylinderMean q K f|≤‖f‖ := by
  unfold finiteBernCylinderMean
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have E := Finset.sum_le_sum (s:=Finset.univ) (fun x _=>show
    |bernWeight q x*f (extendFiniteSupport K x)|≤bernWeight q x*‖f‖ by
    have HW : 0≤bernWeight q x := Finset.prod_nonneg (fun i _=>spinWeight_nonneg hq hQ (x i))
    rw [abs_mul,abs_of_nonneg HW]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _) HW)
  rwa [←Finset.sum_mul,bernWeight_normalized,one_mul] at E

/-- Lift a uniform final-time cylinder estimate on genuinely good states
to an arbitrary prepared line state. No independence between the
smaller-ball seed events is needed; the averaging is through the
previously constructed actual line Markov semigroup. -/
theorem actual_line_final_seed_assembly {q s δ E G : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (hδ : 0≤δ) (hE : 0≤E)
    {B : Type*} [Fintype B] (u : B→ℤ) (r : ℕ) (f : LayoutObs) (x : Layout)
    (hG : |G|≤‖f‖)
    (mix : ∀ y : Layout, (∀ b,¬ballHealthy (u b) r y) →
      |lineLimit q δ f y-G|≤E) :
    |lineLimit q (s+δ) f x-G|≤E+2*‖f‖*(∑ b,actualLineHealthyBall q s x (u b) r) := by
  classical
  let W : LayoutObs := ∑ b,healthyObs (ballSites (u b) r)
  let base := BoundedContinuousFunction.const Layout E + ((2*‖f‖) • W)
  let err := lineLimit q δ f-BoundedContinuousFunction.const Layout G
  have Ept (y : Layout) : |err y|≤base y := by
    simp only [err,base,W,BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.const_apply,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,
      BoundedContinuousFunction.sum_apply]
    have nonneg (b : B) : 0≤healthyObs (ballSites (u b) r) y := by rw [healthyObs_exact]; split <;> norm_num
    by_cases H : ∀ b,¬ballHealthy (u b) r y
    · exact (mix y H).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun b _=>nonneg b)))
    · push_neg at H
      obtain ⟨b,hb⟩ := H
      have H1 : 1≤∑ b,healthyObs (ballSites (u b) r) y :=
        (show 1=healthyObs (ballSites (u b) r) y by rw [healthyObs_exact,if_pos hb]).le.trans
          (Finset.single_le_sum (fun i _=>nonneg i) (Finset.mem_univ b))
      have R := abs_sub (lineLimit q δ f y) G
      have U := lineLimit_abs_actual hq hQ hδ f y
      have J := mul_le_mul_of_nonneg_left H1 (show 0≤2*‖f‖ by positivity)
      linarith only [R,U,hG,J,hE]
  have PM := lineLimit_test_mono hq hQ hs err base (fun z=>(abs_le.mp (Ept z)).2) x
  have PN := lineLimit_test_mono hq hQ hs ((-1:ℝ) • base) err
    (fun z=>by simpa using (abs_le.mp (Ept z)).1) x
  have HE : lineLimit q s err = lineLimit q (s+δ) f-BoundedContinuousFunction.const Layout G := by
    change lineLimit q s (lineLimit q δ f-BoundedContinuousFunction.const Layout G)=_
    have N : (-1:ℝ) • BoundedContinuousFunction.const Layout G = -BoundedContinuousFunction.const Layout G := by
      ext u
      simp [BoundedContinuousFunction.smul_apply]
    have H : (lineLimit q δ f-BoundedContinuousFunction.const Layout G) =
        lineLimit q δ f+((-1:ℝ) • BoundedContinuousFunction.const Layout G) := by
      simp [sub_eq_add_neg,N]
    rw [H,lineLimit_add' hq hQ hs,lineLimit_smul_actual hq hQ hs,lineLimit_const' hq hQ hs,
      ←lineLimit_semigroup hq hQ hs hδ]
    simp [sub_eq_add_neg,N]
  have HB : lineLimit q s base x=E+2*‖f‖*(∑ b,actualLineHealthyBall q s x (u b) r) := by
    unfold base W
    rw [lineLimit_add' hq hQ hs,lineLimit_const' hq hQ hs,lineLimit_smul_actual hq hQ hs,
      lineLimit_sum_actual hq hQ hs]
    simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.const_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,BoundedContinuousFunction.sum_apply,
      lineLimit_eq_actualLineCylinder hq hQ hs,actualLineHealthyBall]
  rw [HE,HB] at PM
  rw [lineLimit_smul_actual hq hQ hs,HE] at PN
  change lineLimit q (s+δ) f x-G≤_ at PM
  have L : -(E+2*‖f‖*(∑ b,actualLineHealthyBall q s x (u b) r))≤
      lineLimit q (s+δ) f x-G := by
    simpa only [BoundedContinuousFunction.smul_apply,smul_eq_mul,neg_mul,one_mul,HB,
      BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.const_apply] using PN
  exact abs_le.mpr ⟨L,PM⟩

#print axioms actual_line_final_seed_assembly
end FA1FLine
