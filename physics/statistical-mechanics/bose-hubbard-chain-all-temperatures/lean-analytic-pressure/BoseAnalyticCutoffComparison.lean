import BoseAnalyticPath

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical

def BlockDifferenceEnvelope {Q R : ℕ} (h : Q ≤ R)
    (X : CMat Q) (Y : CMat R) (X' : Mat (SiteConfig Q)) (Y' : Mat (SiteConfig R)) : Prop :=
  ∀ i j, ‖Y (incl h i) (incl h j) - X i j‖ ≤ Y' (incl h i) (incl h j) - X' i j

theorem norm_sum_cutoff_difference {I L : Type*} [Fintype I] [Fintype L] (e : I ↪ L)
    (X : I → ℂ) (Y : L → ℂ) (X' : I → ℝ) (Y' : L → ℝ)
    (h : ∀ i, ‖Y (e i)-X i‖ ≤ Y' (e i)-X' i)
    (hY : ∀ j, ‖Y j‖ ≤ Y' j) :
    ‖(∑ j,Y j)-(∑ i,X i)‖ ≤ (∑ j,Y' j)-(∑ i,X' i) := by
  let S : Finset L := Finset.univ.map e
  have hs : S ⊆ Finset.univ := Finset.subset_univ S
  have hc : (∑ j ∈ Finset.univ \ S,Y j) + (∑ i,Y (e i)) = ∑ j,Y j := by
    rw [← Finset.sum_map Finset.univ e Y,Finset.sum_sdiff hs]
  have hr : (∑ j ∈ Finset.univ \ S,Y' j) + (∑ i,Y' (e i)) = ∑ j,Y' j := by
    rw [← Finset.sum_map Finset.univ e Y',Finset.sum_sdiff hs]
  rw [←hc,←hr,add_sub_assoc,add_sub_assoc,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hY j))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)))

theorem norm_mul_difference_le (a b c d : ℂ) (A B C D : ℝ)
    (ha : ‖a-c‖ ≤ A-C) (hb : ‖b-d‖ ≤ B-D) (hB : ‖b‖ ≤ B) (hC : ‖c‖ ≤ C) :
    ‖a*b-c*d‖ ≤ A*B-C*D := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  have hA : 0 ≤ A-C := (norm_nonneg _).trans ha
  have hBD : 0 ≤ B-D := (norm_nonneg _).trans hb
  have h1 := mul_le_mul ha hB (norm_nonneg _) hA
  have h2 := mul_le_mul hC hb (norm_nonneg _) ((norm_nonneg _).trans hC)
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem complex_matrix_mul_cutoff_envelope {Q R : ℕ} (h : Q ≤ R)
    (X Z : CMat Q) (Y W : CMat R)
    (X' Z' : Mat (SiteConfig Q)) (Y' W' : Mat (SiteConfig R))
    (h1 : BlockDifferenceEnvelope h X Y X' Y') (h2 : BlockDifferenceEnvelope h Z W Z' W')
    (hX : ∀ i j, ‖X i j‖ ≤ X' i j) (hY : ∀ i j, ‖Y i j‖ ≤ Y' i j)
    (hW : ∀ i j, ‖W i j‖ ≤ W' i j) :
    BlockDifferenceEnvelope h (X*Z) (Y*W) (X'*Z') (Y'*W') := by
  intro i j
  let e : SiteConfig Q ↪ SiteConfig R := ⟨incl h,incl_inj h⟩
  simp only [Matrix.mul_apply]
  exact norm_sum_cutoff_difference e (fun k => X i k * Z k j)
    (fun k => Y (e i) k * W k (e j)) (fun k => X' i k * Z' k j)
    (fun k => Y' (e i) k * W' k (e j))
    (fun k => norm_mul_difference_le _ _ _ _ _ _ _ _ (h1 i k) (h2 k j)
      (hW (e k) (e j)) (hX i k))
    (fun k => by
      rw [norm_mul]
      exact mul_le_mul (hY (e i) k) (hW k (e j)) (norm_nonneg _) ((norm_nonneg _).trans (hY (e i) k)))

theorem complex_factor_same_corner {Q R : ℕ} (h : Q ≤ R) (z : ComplexBondParam)
    (t : ℝ) (i j : SiteConfig Q) :
    complexSiteFactor R z t (incl h i) (incl h j) = complexSiteFactor Q z t i j := by
  by_cases he : i = j
  · subst j
    simp [complexSiteFactor,incl]
  · have hn : incl h i ≠ incl h j := fun h' => he (incl_inj h h')
    simp [complexSiteFactor,Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ hn]

theorem complex_ladder_same_corner {Q R : ℕ} (h : Q ≤ R) (z : ComplexBondParam)
    (b : Bool) (i j : SiteConfig Q) :
    complexWeightedLadder R z b (incl h i) (incl h j) = complexWeightedLadder Q z b i j := by
  simp [complexWeightedLadder,ladder_incl h b i j]

theorem complex_word_cutoff_envelope {Q R : ℕ} (h : Q ≤ R) (z : ComplexBondParam)
    (A B C t : ℝ) (ha : A ≤ z.1.re) (hb : z.2.1.re ≤ B) (hc : ‖z.2.2‖ ≤ Real.sqrt C)
    (es : List Event) (horder : es.Pairwise chronologicalEvent)
    (hlo : ∀ e ∈ es, t ≤ e.time) (hhi : ∀ e ∈ es, e.time ≤ 1) (ht : t ≤ 1) :
    BlockDifferenceEnvelope h (complexHistoryWord Q z t es) (complexHistoryWord R z t es)
      (word Q 1 A B C t es) (word R 1 A B C t es) := by
  have hD (u : ℝ) : BlockDifferenceEnvelope h (complexSiteFactor Q z u) (complexSiteFactor R z u)
      (factor Q 1 A B u) (factor R 1 A B u) := fun i j => by
    rw [complex_factor_same_corner h z u i j, factor_incl h 1 A B u i j]
    simp
  have hL (b : Bool) : BlockDifferenceEnvelope h (complexWeightedLadder Q z b) (complexWeightedLadder R z b)
      (Real.sqrt ((1:ℝ)*C) • ladder Q b) (Real.sqrt ((1:ℝ)*C) • ladder R b) :=
    fun i j => by simp [complex_ladder_same_corner h z b i j,Matrix.smul_apply,ladder_incl h b i j]
  induction es generalizing t with
  | nil => exact hD (1-t)
  | cons e es ih =>
    rw [complexHistoryWord,complexHistoryWord,word,word]
    have he : e.time ≤ 1 := hhi e List.mem_cons_self
    have hs := (List.pairwise_cons.mp horder).2
    have hl : ∀ f ∈ es, e.time ≤ f.time := fun f hf => ((List.pairwise_cons.mp horder).1 f hf).le
    have hh : ∀ f ∈ es, f.time ≤ 1 := fun f hf => hhi f (List.mem_cons_of_mem _ hf)
    have hf (P : ℕ) := complex_factor_envelope P z ha hb (sub_nonneg.mpr (hlo e List.mem_cons_self))
    have hword (P : ℕ) := complex_word_envelope P z A B C e.time ha hb hc es hs hl hh he
    have hlad (P : ℕ) := complex_ladder_envelope P z hc e.up
    exact complex_matrix_mul_cutoff_envelope h _ _ _ _ _ _ _ _
      (complex_matrix_mul_cutoff_envelope h _ _ _ _ _ _ _ _ (ih e.time hs hl hh he) (hL e.up)
        (hword Q) (hword R) (hlad R))
      (hD (e.time-t))
      (complex_matrix_mul_envelope _ _ _ _ (hword Q) (hlad Q))
      (complex_matrix_mul_envelope _ _ _ _ (hword R) (hlad R)) (hf R)

theorem complex_pathKernel_cutoff_envelope {Q R : ℕ} (h : Q ≤ R) (z : ComplexBondParam)
    (A B C : ℝ) (ha : A ≤ z.1.re) (hb : z.2.1.re ≤ B) (hc : ‖z.2.2‖ ≤ Real.sqrt C)
    (es : List Event) (hs : ordered es) :
    ‖(complexHistoryWord R z 0 es).trace - (complexHistoryWord Q z 0 es).trace‖ ≤
      pathKernel R 1 A B C es-pathKernel Q 1 A B C es := by
  let e : SiteConfig Q ↪ SiteConfig R := ⟨incl h,incl_inj h⟩
  exact norm_sum_cutoff_difference e _ _ _ _
      (fun i => complex_word_cutoff_envelope h z A B C 0 ha hb hc es hs.1
        (fun e he => (hs.2 e he).1.le) (fun e he => (hs.2 e he).2.le) zero_le_one i i)
      (fun i => complex_word_envelope R z A B C 0 ha hb hc es hs.1
        (fun e he => (hs.2 e he).1.le) (fun e he => (hs.2 e he).2.le) zero_le_one i i)

#print axioms complex_pathKernel_cutoff_envelope
end BoseTransfer
