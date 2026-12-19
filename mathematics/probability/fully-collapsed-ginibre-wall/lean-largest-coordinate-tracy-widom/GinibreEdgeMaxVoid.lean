import GinibreEdgeCriticalTailLaw

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2500000

def edgeVoidWeight (S : Set (ℝ × ℝ)) : ℝ × ℝ → ℂ :=
  S.indicator (fun _ => (-1 : ℂ))

def edgeNoPoint (n : ℕ) (a : ℝ) (S : Set (ℝ × ℝ)) : ℂ :=
  edgeOriginalChartExpectation n a
    ({x : Fin (n+1) → ℝ × ℝ | ∀ i, x i ∉ S}.indicator (fun _ => (1:ℂ)))

lemma edgeVoidWeight_measurable (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    Measurable (edgeVoidWeight S) := measurable_const.indicator hS

lemma edgeVoidWeight_bound (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ‖edgeVoidWeight S x‖ ≤ 1 := by
  by_cases h : x ∈ S <;> simp [edgeVoidWeight,h]

lemma edgeOfficial_void_eq (n : ℕ) (a : ℝ) (S : Set (ℝ × ℝ)) :
    edgeOfficialLaplace n a (edgeVoidWeight S) = edgeNoPoint n a S := by
  unfold edgeOfficialLaplace edgeNoPoint edgeOriginalChartExpectation
  rw [← bulk_actual_conditioned_chart_identity]
  unfold bulkConditionalChartLaplace bulkOriginalChartExpectation
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  change (∏ i, (1+edgeVoidWeight S (edgeChartEquiv n (x i)))) =
    {z : Fin (n+1) → ℝ × ℝ | ∀ i, z i ∉ S}.indicator (fun _ => (1:ℂ))
      (edgeChartProductEquiv n (n+1) x)
  by_cases h : ∀ i, edgeChartEquiv n (x i) ∉ S
  · have hh : edgeChartProductEquiv n (n+1) x ∈
      {z : Fin (n+1) → ℝ × ℝ | ∀ i, z i ∉ S} := h
    rw [Set.indicator_of_mem hh]
    simp [edgeVoidWeight,h]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hh : edgeChartProductEquiv n (n+1) x ∉
      {z : Fin (n+1) → ℝ × ℝ | ∀ i, z i ∉ S} := fun hz => hz i hi
    rw [Set.indicator_of_notMem hh]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edgeVoidWeight,hi])

lemma edgeNoPoint_clip (n : ℕ) (a : ℝ) (S W : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (hW : MeasurableSet W) :
    ‖edgeNoPoint n a (S ∩ W)-edgeNoPoint n a S‖ ≤
      edgeExistsPoint n a (S \ W) := by
  let M := edgeChartProductEquiv n (n+1)
  let A (D : Set (ℝ × ℝ)) := {x : Fin (n+1) → ℝ × ℝ | ∀ i, x i ∉ D}
  let Y := {x : Fin (n+1) → ℝ × ℝ | ∃ i, x i ∈ S \ W}
  let F (D : Set (ℝ × ℝ)) := (A D).indicator (fun _ => (1:ℝ))
  let G := Y.indicator (fun _ => (1:ℝ))
  have hA (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) : MeasurableSet (A D) := by
    have hh : A D = ⋂ i : Fin (n+1), (fun z : Fin (n+1) → ℝ × ℝ => z i) ⁻¹' Dᶜ := by
      ext z
      simp [A]
    rw [hh]
    exact MeasurableSet.iInter (fun i => measurable_pi_apply i hD.compl)
  have hY : MeasurableSet Y := by
    have hh : Y = ⋃ i : Fin (n+1), (fun z : Fin (n+1) → ℝ × ℝ => z i) ⁻¹' (S \ W) := by
      ext z
      simp [Y]
    rw [hh]
    exact MeasurableSet.iUnion (fun i => measurable_pi_apply i (hS.diff hW))
  have hFm (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) : Measurable (F D) :=
    measurable_const.indicator (hA D hD)
  have hGm : Measurable G := measurable_const.indicator hY
  have hFb (D : Set (ℝ × ℝ)) (x : Fin (n+1) → ℝ × ℝ) : 0 ≤ F D x ∧ F D x ≤ 1 := by
    by_cases hx : x ∈ A D <;> simp [F,hx]
  have hGb (x : Fin (n+1) → ℝ × ℝ) : |G x| ≤ 1 := by
    by_cases hx : x ∈ Y <;> simp [G,hx]
  have hmono (x : Fin (n+1) → ℝ × ℝ) : F S x ≤ F (S ∩ W) x := by
    have hinc : A S ⊆ A (S ∩ W) := fun _ hx i hi => hx i hi.1
    unfold F
    by_cases h : x ∈ A S
    · simp [h,hinc h]
    · exact (show (0:ℝ) ≤ (A (S ∩ W)).indicator (fun _ => 1) x from (hFb _ _).1) |>.trans' (by simp [h])
  have hnear (x : Fin (n+1) → ℝ × ℝ) : F (S ∩ W) x-F S x ≤ G x := by
    by_cases hy : x ∈ Y
    · rw [show G x = 1 from Set.indicator_of_mem hy _]
      linarith [(hFb (S ∩ W) x).2,(hFb S x).1]
    · have he : x ∈ A S ↔ x ∈ A (S ∩ W) := by
        constructor
        · exact fun hx i hi => hx i hi.1
        · intro hx i hi
          by_cases hwi : x i ∈ W
          · exact hx i ⟨hi,hwi⟩
          · exact hy ⟨i,hi,hwi⟩
      unfold F G
      by_cases h : x ∈ A S
      · simp [h,he.1 h,hy]
      · have hn : x ∉ A (S ∩ W) := fun hw => h (he.2 hw)
        simp [h,hn,hy]
  let x₁ := F (S ∩ W) ∘ M
  let x₀ := F S ∘ M
  let y := G ∘ M
  have hf₁ : Measurable x₁ := (hFm _ (hS.inter hW)).comp M.measurable
  have hf₀ : Measurable x₀ := (hFm _ hS).comp M.measurable
  have hbm (h : Set (ℝ × ℝ)) (z : Fin (n+1) → ℝ × ℝ) : |F h (M z)| ≤ 1 := by
    rw [abs_of_nonneg (hFb _ _).1]
    exact (hFb _ _).2
  have hAbs (z) : |x₁ z-x₀ z| ≤ 1 := by
    change |F (S ∩ W) (M z)-F S (M z)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono _))]
    linarith [(hFb (S ∩ W) (M z)).2,(hFb S (M z)).1]
  let E := bulkOriginalChartExpectation n (Real.sqrt 2) a
  have hd := bulkOriginalChartExpectation_mono n (Real.sqrt 2) a
    (fun z => x₁ z-x₀ z) y (hf₁.sub hf₀) (hGm.comp M.measurable)
    1 1 hAbs (fun _ => hGb _) (fun _ => hnear _)
  have hpos := bulkOriginalChartExpectation_mono n (Real.sqrt 2) a
    x₀ x₁ hf₀ hf₁ 1 1 (hbm _) (hbm _) (fun _ => hmono _)
  have hlin := bulkOriginalChartExpectation_sub n (Real.sqrt 2) a
    (fun z => (x₁ z:ℂ)) (fun z => (x₀ z:ℂ))
    (Complex.continuous_ofReal.measurable.comp hf₁) (Complex.continuous_ofReal.measurable.comp hf₀)
    (fun z => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hbm _ z)
    (fun z => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hbm _ z)
  change (E (fun z => ((x₁ z-x₀ z:ℝ):ℂ))).re ≤ (E (fun z => (y z:ℂ))).re at hd
  simp only [Complex.ofReal_sub] at hd
  change E (fun z => (x₁ z:ℂ)-(x₀ z:ℂ)) = E (fun z => (x₁ z:ℂ))-E (fun z => (x₀ z:ℂ)) at hlin
  rw [hlin] at hd
  have hCast (D : Set (ℝ × ℝ)) (z : Fin (n+1) → ℝ × ℝ) :
      (F D z : ℂ) = (A D).indicator (fun _ => (1:ℂ)) z := by
    by_cases h : z ∈ A D <;> simp [F,h]
  have hCastY (z : Fin (n+1) → ℝ × ℝ) :
      (G z : ℂ) = Y.indicator (fun _ => (1:ℂ)) z := by
    by_cases h : z ∈ Y <;> simp [G,h]
  have hreal₁ := bulkOriginalChartExpectation_ofReal n (Real.sqrt 2) a x₁
  have hreal₀ := bulkOriginalChartExpectation_ofReal n (Real.sqrt 2) a x₀
  have he (D : Set (ℝ × ℝ)) : edgeNoPoint n a D = E (fun z => (F D (M z):ℂ)) := by
    unfold edgeNoPoint edgeOriginalChartExpectation E
    simp only [Function.comp_def,hCast,A,M]
  rw [he,he]
  change ‖E (fun z => (x₁ z:ℂ))-E (fun z => (x₀ z:ℂ))‖ ≤ edgeExistsPoint n a (S \ W)
  change E (fun z => (x₁ z:ℂ)) = ((E (fun z => (x₁ z:ℂ))).re:ℂ) at hreal₁
  change E (fun z => (x₀ z:ℂ)) = ((E (fun z => (x₀ z:ℂ))).re:ℂ) at hreal₀
  rw [hreal₁,hreal₀,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change (E (fun z => (x₀ z:ℂ))).re ≤ (E (fun z => (x₁ z:ℂ))).re at hpos
  rw [abs_of_nonneg (sub_nonneg.mpr hpos)]
  simp only [Complex.sub_re] at hd
  refine hd.trans_eq ?_
  unfold edgeExistsPoint edgeOriginalChartExpectation E y
  simp only [Function.comp_def,hCastY,Y]
  rfl

#print axioms edgeOfficial_void_eq
#print axioms edgeNoPoint_clip
end
end GinibreWall
