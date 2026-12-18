import FA1FLineClockOperators
import FA1FLineMaskedClockSpeed
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine

abbrev DependsOn (f : LayoutObs) (K : Finset ℤ) : Prop :=
  ∀ x y, (∀ j ∈ K,x j=y j) → f x=f y

variable {A : Type*} [Fintype A] [Nonempty A]

lemma poissonWordTerm_summable_bounded (site : A→ℤ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1)
    (ht : 0≤t) {F : List Ring→ℝ} {C : ℝ} (_hC : 0≤C) (H : ∀ l, |F l|≤C) :
    Summable (poissonWordTerm site q t F) := by
  let c := (Fintype.card A:ℝ)*t
  have HC : 0≤c := by unfold c; positivity
  have HB : Summable (fun k : ℕ=>C*(c^k/(k.factorial:ℝ))) := by
    have H' := NormedSpace.expSeries_summable' (𝕂:=ℝ) c
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • c^k) at H'
    simpa only [smul_eq_mul,inv_mul_eq_div] using H'.mul_left C
  apply HB.of_norm_bounded
  intro k
  have HP : 0≤c^k/(k.factorial:ℝ) := by positivity
  have HD : |wordExpectation site q k F|≤C := by
    apply abs_le.mpr
    exact ⟨(wordExpectation_const site q (-C) k).symm.trans_le <|
        wordExpectation_mono site hq hQ k (fun l _=>(abs_le.mp (H l)).1),
      (wordExpectation_mono site hq hQ k (fun l _=>(abs_le.mp (H l)).2)).trans_eq
        (wordExpectation_const site q C k)⟩
  change ‖c^k/(k.factorial:ℝ)*wordExpectation site q k F‖≤_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg HP,mul_comm C]
  exact mul_le_mul_of_nonneg_left HD HP

lemma clockExpectation_sub (site : A→ℤ) (q t : ℝ) {F G : List Ring→ℝ}
    (hF : Summable (poissonWordTerm site q t F)) (hG : Summable (poissonWordTerm site q t G)) :
    clockExpectation site q t (fun l=>F l-G l) =
      clockExpectation site q t F-clockExpectation site q t G := by
  have H : (fun l=>F l-G l)=(fun l=>F l+(-1)*G l) := by funext l; ring
  rw [H,clockExpectation_add site q t hF,clockExpectation_scale]
  · ring
  · rw [poissonWordTerm_scale]; exact hG.mul_left (-1)

lemma clockExpectation_le_of_abs_bound (site : A→ℤ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {F G : List Ring→ℝ} (HF : Summable (poissonWordTerm site q t F))
    (HG : Summable (poissonWordTerm site q t G)) (H : ∀ l, F l≤G l) :
    clockExpectation site q t F≤clockExpectation site q t G := by
  change _*(∑' k, poissonWordTerm site q t F k) ≤ _*(∑' k, poissonWordTerm site q t G k)
  exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (poissonWordTerm_mono site hq hQ ht H) HF HG)
    (Real.exp_nonneg _)

lemma clockExpectation_union_sum (site : A→ℤ) (q t : ℝ) (S : Finset ℤ)
    (F : ℤ→List Ring→ℝ) (hf : ∀ j ∈ S, Summable (poissonWordTerm site q t (F j))) :
    clockExpectation site q t (fun l=>∑ j ∈ S,F j l)=∑ j ∈ S,clockExpectation site q t (F j) := by
  have HE : ∀ K : Finset ℤ, K⊆S →
      poissonWordTerm site q t (fun l=>∑ j ∈ K,F j l) = ∑ j ∈ K,poissonWordTerm site q t (F j) := by
    classical
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro hK
      simp only [Finset.sum_empty]
      have H := poissonWordTerm_scale site q t 0 (fun _=>1)
      simpa only [zero_mul,zero_smul] using H
    | insert j K hj ih =>
      intro hK
      simp only [Finset.sum_insert hj,poissonWordTerm_add,ih (Finset.subset_insert j K |>.trans hK)]
  change Real.exp _*(∑' k,poissonWordTerm site q t (fun l=>∑ j ∈ S,F j l) k) = _
  rw [HE S (Finset.Subset.refl S)]
  simp only [Finset.sum_apply]
  rw [Summable.tsum_finsetSum (fun j hj=>hf j hj),Finset.mul_sum]
  rfl

lemma clock_cylinder_test_difference {q t : ℝ} (site : A↪ℤ)
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (x y : Layout) (M N : ℤ→Bool)
    (f : LayoutObs) (K : Finset ℤ) (hK : DependsOn f K) (d : ℕ)
    (HM : ∀ j ∈ K, ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → M i=N i)
    (Hxy : ∀ j ∈ K, ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i) :
    |clockExpectation site q t (fun l=>f (runMasked M l x))
      -clockExpectation site q t (fun l=>f (runMasked N l y))| ≤
      (2*‖f‖)*(K.card:ℝ)*(2*t^d/(d.factorial:ℝ)) := by
  classical
  let F := fun l : List Ring => f (runMasked M l x)
  let G := fun l : List Ring => f (runMasked N l y)
  let W (j : ℤ) := maskedMismatchIndicator M N x y j
  let C := 2*‖f‖
  have WN (j : ℤ) (l : List Ring) : 0≤W j l := by unfold W maskedMismatchIndicator; split <;> norm_num
  have H (l : List Ring) : |F l-G l|≤C*(∑ j ∈ K,W j l) := by
    by_cases E : ∀ j ∈ K, runMasked M l x j=runMasked N l y j
    · rw [show F l=G l from hK _ _ E,sub_self,abs_zero]
      exact mul_nonneg (by unfold C; positivity) (Finset.sum_nonneg fun j _=>WN j l)
    · push_neg at E
      obtain ⟨j,hj,hj'⟩ := E
      have HE : 1≤∑ i ∈ K,W i l :=
        (show 1=W j l by simp [W,maskedMismatchIndicator,hj']).le.trans
          (Finset.single_le_sum (fun i _=>WN i l) hj)
      have HH : |F l-G l|≤C := by
        apply (abs_sub ..).trans
        have H1 := f.norm_coe_le_norm (runMasked M l x)
        have H2 := f.norm_coe_le_norm (runMasked N l y)
        rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
        simpa [F,G,C,two_mul] using add_le_add H1 H2
      exact HH.trans ((by simp : C=C*1).le.trans (mul_le_mul_of_nonneg_left HE (by unfold C; positivity)))
  have HS (F' : List Ring→ℝ) (B : ℝ) (hB : 0≤B) (hV : ∀ l, |F' l|≤B) :
      Summable (poissonWordTerm site q t F') := poissonWordTerm_summable_bounded site hq hQ ht hB hV
  have HSf : Summable (poissonWordTerm site q t F) := HS F ‖f‖ (norm_nonneg _)
    (fun l=>by simpa only [F,Real.norm_eq_abs] using f.norm_coe_le_norm (runMasked M l x))
  have HSg : Summable (poissonWordTerm site q t G) := HS G ‖f‖ (norm_nonneg _)
    (fun l=>by simpa only [G,Real.norm_eq_abs] using f.norm_coe_le_norm (runMasked N l y))
  have HSw (j : ℤ) : Summable (poissonWordTerm site q t (W j)) := HS (W j) 1 zero_le_one
    (fun l=>by unfold W maskedMismatchIndicator; split <;> norm_num)
  have HSR : Summable (poissonWordTerm site q t (fun l=>C*(∑ j ∈ K,W j l))) := by
    apply HS _ (C*K.card) (by unfold C; positivity)
    intro l
    rw [abs_of_nonneg (mul_nonneg (by unfold C; positivity) (Finset.sum_nonneg fun j _=>WN j l))]
    apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
    simpa using (Finset.sum_le_sum (s:=K) fun j _=>show W j l ≤ 1 by
      unfold W maskedMismatchIndicator; split <;> norm_num)
  have HW (j : ℤ) (hj : j ∈ K) : clockExpectation site q t (W j) ≤ 2*t^d/(d.factorial:ℝ) :=
    actual_masked_line_shared_clock_finite_speed site hq hQ ht M N x y j d (HM j hj) (Hxy j hj)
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

#print axioms clock_cylinder_test_difference
end FA1FLine
