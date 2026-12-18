import FA1FLineKernelJoin
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront (End)

def lineBox (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)
lemma lineBox_nonempty (N : ℕ) : (lineBox N).Nonempty := by
  refine ⟨0,?_⟩
  simp [lineBox]

def activeMask (S : Finset ℤ) (j : ℤ) : Bool := decide (j ∈ S)

def lineBoxOperator (N : ℕ) (q t : ℝ) : End LayoutObs :=
  NormedSpace.exp ℝ (t • physicalSiteGenerator (lineBox N) q)

lemma lineBox_mono {n m : ℕ} (h : n≤m) : lineBox n⊆lineBox m := by
  intro j hj
  simp only [lineBox,Finset.mem_Icc] at hj ⊢
  omega

lemma lineBoxFilter {n m : ℕ} (h : n≤m) :
    (lineBox m).filter (fun j=>activeMask (lineBox n) j) = lineBox n := by
  ext j
  simp only [Finset.mem_filter,activeMask,decide_eq_true_eq]
  constructor
  · exact And.right
  · exact fun H=>⟨lineBox_mono h H,H⟩

lemma lineBoxOperator_on_larger_tape {n m : ℕ} (H : n≤m) (q t : ℝ)
    (f : LayoutObs) (x : Layout) :
    lineBoxOperator n q t f x =
      clockExpectation (fun i : lineBox m=>i.val) q t (fun l=>f (runMasked (activeMask (lineBox n)) l x)) := by
  rw [←maskedClockExp_word,maskedClockGenerator_filter (lineBox m) (lineBox_nonempty m),
    lineBoxFilter H]
  rfl

lemma every_finite_sites_in_box (K : Finset ℤ) : ∃ B : ℕ, K⊆lineBox B := by
  let B := ∑ j ∈ K, j.natAbs
  refine ⟨B,?_⟩
  intro j hj
  have E : j.natAbs≤B := Finset.single_le_sum (fun i _=>Nat.zero_le i.natAbs) hj
  rw [show j ∈ lineBox B ↔ -(B:ℤ) ≤ j ∧ j ≤ (B:ℤ) by simp [lineBox]]
  omega

lemma activeMasks_match_on_window {n m B d : ℕ} (hn : B+d≤n) (hm : B+d≤m)
    {j : ℤ} (hj : j ∈ lineBox B) (i : ℤ) (hi : j-(d:ℤ) < i) (hi' : i < j+(d:ℤ)) :
    activeMask (lineBox n) i=activeMask (lineBox m) i := by
  have H : i ∈ lineBox (B+d) := by
    simp only [lineBox,Finset.mem_Icc] at hj ⊢
    omega
  simp [activeMask,lineBox_mono hn H,lineBox_mono hm H]

theorem lineBox_same_law_Cauchy (q t : ℝ) (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K) (x : Layout) :
    CauchySeq (fun N=>lineBoxOperator N q t f x) := by
  obtain ⟨B,HB⟩ := every_finite_sites_in_box K
  let b (d : ℕ) := t^d/(d.factorial:ℝ)
  have hs : Summable b := by
    have H := NormedSpace.expSeries_summable' (𝕂:=ℝ) t
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • t^k) at H
    simpa only [b,smul_eq_mul,inv_mul_eq_div] using H
  have HS : Tendsto (fun d : ℕ=>(2*‖f‖)*(K.card:ℝ)*(2*b d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hs.tendsto_atTop_zero.const_mul (2:ℝ)).const_mul ((2*‖f‖)*(K.card:ℝ))
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := (HS.eventually_lt_const hε).exists
  refine ⟨B+d,fun n hn m hm=>?_⟩
  let M := max n m
  letI : Nonempty (lineBox M) := ⟨⟨0,by simp [lineBox]⟩⟩
  let e : (lineBox M : Finset ℤ) ↪ ℤ := Function.Embedding.subtype _
  rw [Real.dist_eq,lineBoxOperator_on_larger_tape (m:=M) (le_max_left n m),
    lineBoxOperator_on_larger_tape (m:=M) (le_max_right n m)]
  exact (clock_cylinder_test_difference e hq hQ ht x x (activeMask (lineBox n)) (activeMask (lineBox m)) f K hK d
    (fun j hj i hi hi'=>activeMasks_match_on_window hn hm (HB hj) i hi hi') (fun _ _ _ _ _=>rfl)).trans_lt
      (by simpa [b,mul_div_assoc] using hd)

def actualLineCylinder (q t : ℝ) (f : LayoutObs) (x : Layout) : ℝ :=
  limUnder atTop (fun N=>lineBoxOperator N q t f x)

lemma actualLineCylinder_tendsto (q t : ℝ) (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K) (x : Layout) :
    Tendsto (fun N=>lineBoxOperator N q t f x) atTop (𝓝 (actualLineCylinder q t f x)) := by
  obtain ⟨g,H⟩ := cauchySeq_tendsto_of_complete (lineBox_same_law_Cauchy q t hq hQ ht f K hK x)
  unfold actualLineCylinder
  rwa [H.limUnder_eq]

/-- Genuine actual-line persistence of cylinder bounds from the finite common
clock construction, with the same absolute lattice and cylinder event. -/
theorem actualLineCylinder_same_clock_comparison (q t : ℝ) (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K) (x y : Layout) (d : ℕ)
    (H : ∀ j ∈ K,∀ i, j-(d:ℤ) < i → i <j+(d:ℤ) → x i=y i) :
    |actualLineCylinder q t f x-actualLineCylinder q t f y| ≤
      (2*‖f‖)*(K.card:ℝ)*(2*t^d/(d.factorial:ℝ)) := by
  have T := ((actualLineCylinder_tendsto q t hq hQ ht f K hK x).sub
    (actualLineCylinder_tendsto q t hq hQ ht f K hK y)).abs
  apply le_of_tendsto T
  refine Eventually.of_forall fun N=>?_
  letI : Nonempty (lineBox N) := ⟨⟨0,by simp [lineBox]⟩⟩
  let e : (lineBox N : Finset ℤ) ↪ ℤ := Function.Embedding.subtype _
  rw [lineBoxOperator_on_larger_tape (m:=N) (le_refl N),lineBoxOperator_on_larger_tape (m:=N) (le_refl N)]
  exact clock_cylinder_test_difference e hq hQ ht x y (activeMask (lineBox N))
    (activeMask (lineBox N)) f K hK d (fun _ _ _ _ _=>rfl) H

#print axioms actualLineCylinder_same_clock_comparison
end FA1FLine
