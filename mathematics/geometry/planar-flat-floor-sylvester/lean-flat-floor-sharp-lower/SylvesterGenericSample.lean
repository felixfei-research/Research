import SylvesterSliceArea

open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace SylvesterTriangle

theorem massLaw_data_ae {m : ℕ} {K : Set Plane} (hm : MeasurableSet K) :
    ∀ᵐ x ∂massLaw m K, ∀ i, x i ∈ K := by
  unfold massLaw
  have h := Measure.restrict_pi_pi (fun _ : Fin m => (volume : Measure Plane)) (fun _ => K)
  rw [← h]
  have E : {x : Fin m → Plane | ∀ i, x i ∈ K} = univ.pi fun _ => K := by
    ext x; simp
  change ∀ᵐ x ∂((Measure.pi (fun _ : Fin m => (volume : Measure Plane))).restrict (univ.pi fun _ => K)),
    x ∈ {x : Fin m → Plane | ∀ i, x i ∈ K}
  rw [E]
  exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => hm)

theorem massLaw_eval_null {m : ℕ} {K N : Set Plane} (i : Fin m)
    (hN : MeasurableSet N) (hn : volume N = 0) :
    massLaw m K {x | x i ∈ N} = 0 := by
  let C : Fin m → Set Plane := fun j => if j=i then N else univ
  have he : {x : Fin m → Plane | x i ∈ N} = univ.pi C := by
    ext x
    simp only [mem_setOf_eq,mem_pi,mem_univ,true_implies]
    exact ⟨fun hx j => by by_cases he : j=i <;> simp [C,he,hx],
      fun h => by simpa [C] using h i⟩
  rw [he]
  unfold massLaw
  rw [Measure.pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [show C i=N by simp [C],Measure.restrict_apply hN]
  exact measure_mono_null inter_subset_left hn

theorem apexes_avoid_two_lines {m : ℕ} {K : Set Plane} (i : Fin (m+1)) (j : Fin m) :
    ∀ᵐ x ∂massLaw (m+1) K,
      (x (i.succAbove j)).2 ≠ (x i).2 ∧
      (x (i.succAbove j)).1 * (x i).2 ≠ (x i).1*(x (i.succAbove j)).2 ∧
      (x (i.succAbove j)).1 * (x i).2 ≠ (x i).2+((x i).1-1)*(x (i.succAbove j)).2
        ∨ (x i).2 ≤ 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Plane) i
  let μ := (volume : Measure Plane).restrict K
  have hm : MeasurePreserving e (massLaw (m+1) K) (μ.prod (massLaw m K)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) i
  have h (p : Plane) : ∀ᵐ x ∂massLaw m K,
      ((x j).2 ≠ p.2 ∧ (x j).1*p.2 ≠ p.1*(x j).2 ∧
       (x j).1*p.2 ≠ p.2+(p.1-1)*(x j).2) ∨ p.2 ≤ 0 := by
    by_cases hp : 0 < p.2
    · let N₁ : Set Plane := {q | q.2 = p.2}
      let N₂ : Set Plane := {q | q.1 = 0+(p.1/p.2)*q.2}
      let N₃ : Set Plane := {q | q.1 = 1+((p.1-1)/p.2)*q.2}
      have hs1 : MeasurableSet N₁ := (isClosed_eq continuous_snd continuous_const).measurableSet
      have hs2 : MeasurableSet N₂ := (isClosed_eq continuous_fst
        (continuous_const.add (continuous_const.mul continuous_snd))).measurableSet
      have hs3 : MeasurableSet N₃ := (isClosed_eq continuous_fst
        (continuous_const.add (continuous_const.mul continuous_snd))).measurableSet
      have h₁ : ∀ᵐ x ∂massLaw m K, x j ∉ N₁ := ae_iff.mpr
        (by simpa using massLaw_eval_null (K:=K) j hs1 (sameHeight_null p))
      have h₂ : ∀ᵐ x ∂massLaw m K, x j ∉ N₂ := ae_iff.mpr
        (by simpa using massLaw_eval_null (K:=K) j hs2 (graphLine_null (p.1/p.2) 0))
      have h₃ : ∀ᵐ x ∂massLaw m K, x j ∉ N₃ := ae_iff.mpr
        (by simpa using massLaw_eval_null (K:=K) j hs3 (graphLine_null ((p.1-1)/p.2) 1))
      filter_upwards [h₁,h₂,h₃] with x h1 h2 h3
      refine Or.inl ⟨h1,?_ ,?_⟩
      · intro hh
        apply h2
        change (x j).1 = 0+(p.1/p.2)*(x j).2
        rw [zero_add,div_mul_eq_mul_div,eq_div_iff hp.ne']
        exact hh
      · intro hh
        apply h3
        change (x j).1 = 1+((p.1-1)/p.2)*(x j).2
        have e : 1+((p.1-1)/p.2)*(x j).2 =
            (p.2+(p.1-1)*(x j).2)/p.2 := by field_simp <;> ring
        rw [e,eq_div_iff hp.ne']
        exact hh
    · exact Filter.Eventually.of_forall fun _ => Or.inr (le_of_not_gt hp)
  letI : SigmaFinite (massLaw m K) := by unfold massLaw; infer_instance
  have hs : Continuous fun q : Plane × (Fin m → Plane) => q.2 j :=
    (continuous_apply j).comp continuous_snd
  have hmeas : MeasurableSet {q : Plane × (Fin m → Plane) |
      ((q.2 j).2 ≠ q.1.2 ∧ (q.2 j).1*q.1.2 ≠ q.1.1*(q.2 j).2 ∧
        (q.2 j).1*q.1.2 ≠ q.1.2+(q.1.1-1)*(q.2 j).2) ∨ q.1.2 ≤ 0} :=
    (((isClosed_eq hs.snd continuous_fst.snd).measurableSet.compl).inter
      (((isClosed_eq (hs.fst.mul continuous_fst.snd)
        (continuous_fst.fst.mul hs.snd)).measurableSet.compl).inter
        ((isClosed_eq (hs.fst.mul continuous_fst.snd)
          (continuous_fst.snd.add ((continuous_fst.fst.sub continuous_const).mul hs.snd))).measurableSet.compl))).union
        (isClosed_le continuous_fst.snd continuous_const).measurableSet
  have hAE : ∀ᵐ q : Plane × (Fin m → Plane) ∂μ.prod (massLaw m K),
      ((q.2 j).2 ≠ q.1.2 ∧ (q.2 j).1*q.1.2 ≠ q.1.1*(q.2 j).2 ∧
        (q.2 j).1*q.1.2 ≠ q.1.2+(q.1.1-1)*(q.2 j).2) ∨ q.1.2 ≤ 0 :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr (Filter.Eventually.of_forall h)
  have hout := hm.quasiMeasurePreserving.tendsto_ae hAE
  simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.succAbove] using hout

end SylvesterTriangle
