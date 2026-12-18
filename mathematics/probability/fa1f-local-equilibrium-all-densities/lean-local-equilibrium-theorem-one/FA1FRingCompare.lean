import FA1FRingClockLaw
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
variable {A : Type*} [Fintype A] [Nonempty A]
lemma cyclic_cylinder_tape_difference {q t : ℝ} (site : A↪ℤ)
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (m origin : ℤ) (x y : Layout)
    (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K) (d : ℕ)
    (HL : ∀ j ∈ K, origin≤j-(d:ℤ)+1) (HR : ∀ j ∈ K, j+(d:ℤ)≤origin+m)
    (Hxy : ∀ j ∈ K, ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i) :
    |clockExpectation site q t (fun l=>f (runCyclicChart m origin l x))
      -clockExpectation site q t (fun l=>f (run l y))| ≤
      (2*‖f‖)*(K.card:ℝ)*(2*t^d/(d.factorial:ℝ)) := by
  classical
  let F := fun l : List Ring => f (runCyclicChart m origin l x)
  let G := fun l : List Ring => f (run l y)
  let W (j : ℤ) := cyclicMismatchIndicator m origin x y j
  let C := 2*‖f‖
  have WN (j : ℤ) (l : List Ring) : 0≤W j l := by unfold W cyclicMismatchIndicator; split <;> norm_num
  have H (l : List Ring) : |F l-G l|≤C*(∑ j ∈ K,W j l) := by
    by_cases E : ∀ j ∈ K, runCyclicChart m origin l x j=run l y j
    · rw [show F l=G l from hK _ _ E,sub_self,abs_zero]
      exact mul_nonneg (by unfold C; positivity) (Finset.sum_nonneg fun j _=>WN j l)
    · push_neg at E
      obtain ⟨j,hj,hj'⟩ := E
      have HE : 1≤∑ i ∈ K,W i l :=
        (show 1=W j l by simp [W,cyclicMismatchIndicator,hj']).le.trans
          (Finset.single_le_sum (fun i _=>WN i l) hj)
      have HH : |F l-G l|≤C := by
        apply (abs_sub ..).trans
        have H1 := f.norm_coe_le_norm (runCyclicChart m origin l x)
        have H2 := f.norm_coe_le_norm (run l y)
        rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
        simpa [F,G,C,two_mul] using add_le_add H1 H2
      exact HH.trans ((by simp : C=C*1).le.trans (mul_le_mul_of_nonneg_left HE (by unfold C; positivity)))
  have HS (F' : List Ring→ℝ) (B : ℝ) (hB : 0≤B) (hV : ∀ l, |F' l|≤B) :
      Summable (poissonWordTerm site q t F') := poissonWordTerm_summable_bounded site hq hQ ht hB hV
  have HSf : Summable (poissonWordTerm site q t F) := HS F ‖f‖ (norm_nonneg _)
    (fun l=>by simpa only [F,Real.norm_eq_abs] using f.norm_coe_le_norm (runCyclicChart m origin l x))
  have HSg : Summable (poissonWordTerm site q t G) := HS G ‖f‖ (norm_nonneg _)
    (fun l=>by simpa only [G,Real.norm_eq_abs] using f.norm_coe_le_norm (run l y))
  have HSw (j : ℤ) : Summable (poissonWordTerm site q t (W j)) := HS (W j) 1 zero_le_one
    (fun l=>by unfold W cyclicMismatchIndicator; split <;> norm_num)
  have HSR : Summable (poissonWordTerm site q t (fun l=>C*(∑ j ∈ K,W j l))) := by
    apply HS _ (C*K.card) (by unfold C; positivity)
    intro l
    rw [abs_of_nonneg (mul_nonneg (by unfold C; positivity) (Finset.sum_nonneg fun j _=>WN j l))]
    apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
    simpa using (Finset.sum_le_sum (s:=K) fun j _=>show W j l ≤ 1 by
      unfold W cyclicMismatchIndicator; split <;> norm_num)
  have HW (j : ℤ) (hj : j ∈ K) : clockExpectation site q t (W j) ≤ 2*t^d/(d.factorial:ℝ) :=
    actual_cyclic_line_shared_clock_finite_speed site hq hQ ht m origin x y j d (HL j hj) (HR j hj) (Hxy j hj)
  have HWsum : clockExpectation site q t (fun l=>C*(∑ j ∈ K,W j l)) ≤
      C*(K.card:ℝ)*(2*t^d/(d.factorial:ℝ)) := by
    rw [clockExpectation_scale,clockExpectation_union_sum site q t K W (fun j _=>HSw j),mul_assoc C (K.card:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
    simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum fun j hj=>HW j hj)
  change |clockExpectation site q t F-clockExpectation site q t G| ≤ _
  apply abs_le.mpr
  constructor
  · have R := clockExpectation_le_of_abs_bound site hq hQ ht
      (show Summable (poissonWordTerm site q t (fun l=>G l-F l)) by
        rw [show (fun l=>G l-F l)=(fun l=>G l+(-1)*F l) by funext l; ring,
          poissonWordTerm_add,poissonWordTerm_scale]; exact HSg.add (HSf.mul_left (-1)))
      HSR (fun l=>(by rw [←neg_sub]; exact neg_le_abs _ : G l-F l≤|F l-G l|).trans (H l))
    rw [clockExpectation_sub site q t HSg HSf] at R
    linarith only [R, HWsum]
  · have R := clockExpectation_le_of_abs_bound site hq hQ ht
      (show Summable (poissonWordTerm site q t (fun l=>F l-G l)) by
        rw [show (fun l=>F l-G l)=(fun l=>F l+(-1)*G l) by funext l; ring,
          poissonWordTerm_add,poissonWordTerm_scale]; exact HSf.add (HSg.mul_left (-1)))
      HSR (fun l=>(le_abs_self _).trans (H l))
    rw [clockExpectation_sub site q t HSf HSg] at R
    exact R.trans HWsum

/-- The genuine cyclic law on one period and the actual infinite-line law
share interior cylinders up to the explicit same-clock finite-speed error. -/
theorem actual_ring_line_comparison {q t : ℝ} {m origin : ℤ} (hm : 0<m)
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (x : CyclicLayout m origin) (y : Layout)
    (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K) (d : ℕ)
    (HL : ∀ j ∈ K, origin≤j-(d:ℤ)+1) (HR : ∀ j ∈ K, j+(d:ℤ)≤origin+m)
    (Hxy : ∀ j ∈ K, ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → cyclicLift m origin hm x i=y i) :
    |clockExpectation (fun i : cyclicSites m origin=>i.val) q t
      (fun tape=>f (cyclicLift m origin hm (cyclicFiniteRun hm tape x)))
      - actualLineCylinder q t f y| ≤ (2*‖f‖)*(K.card:ℝ)*(2*t^d/(d.factorial:ℝ)) := by
  let v := clockExpectation (fun i : cyclicSites m origin=>i.val) q t
    (fun tape=>f (cyclicLift m origin hm (cyclicFiniteRun hm tape x)))
  have J := ((tendsto_const_nhds (x:=v)).sub (actualLineCylinder_tendsto q t hq hQ ht f K hK y)).abs
  apply le_of_tendsto J
  obtain ⟨B,hB⟩ := every_finite_sites_in_box (cyclicSites m origin)
  filter_upwards [eventually_ge_atTop B] with N HN
  letI : Nonempty (lineBox N) := ⟨⟨0,by simp [lineBox]⟩⟩
  let site : (lineBox N : Finset ℤ) ↪ ℤ := Function.Embedding.subtype _
  have HP : cyclicSites m origin⊆lineBox N := hB.trans (lineBox_mono HN)
  change |v-lineBoxOperator N q t f y|≤_
  dsimp [v]
  simp_rw [←actual_ring_run_exact hm]
  rw [←actual_ring_poisson_padding_exact hm (lineBox N) HP,lineBoxOperator_all_tape]
  exact cyclic_cylinder_tape_difference site hq hQ ht m origin (cyclicLift m origin hm x) y
    f K hK d HL HR Hxy

#print axioms actual_ring_line_comparison
end FA1FLine
