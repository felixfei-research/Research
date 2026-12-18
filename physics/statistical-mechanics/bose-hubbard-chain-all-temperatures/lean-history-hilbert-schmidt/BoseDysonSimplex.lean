import BoseDysonPositive
import BoseSimplex
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open scoped BigOperators Matrix Matrix.Norms.Operator
open Set MeasureTheory intervalIntegral
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def timeWord (A B : Mat ι) : (m : ℕ) → ℝ → Times m → Mat ι
  | 0,T,_ => matExp A T
  | n+1,T,x =>
    matExp A (T-x (Fin.last n))*B*timeWord A B n (x (Fin.last n)) (Fin.init x)

theorem timeWord_cont (A B : Mat ι) (n : ℕ) :
    Continuous (Function.uncurry (timeWord A B n)) := by
  induction n with
  | zero => exact (matExp_continuous A).comp continuous_fst
  | succ n ih =>
    have hx : Continuous fun p : ℝ × Times (n+1) => p.2 (Fin.last n) :=
      (continuous_apply _).comp continuous_snd
    have hD : Continuous (fun p : ℝ × Times (n+1) => (p.2 (Fin.last n),Fin.init p.2)) :=
      hx.prodMk (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)
    exact (((matExp_continuous A).comp (continuous_fst.sub hx)).mul continuous_const).mul (ih.comp hD)

def simplexTerm (A B : Mat ι) (n : ℕ) (T : ℝ) :=
  ∫ x in timeSimplex n T, timeWord A B n T x

theorem simplexTerm_integrable (A B : Mat ι) (n : ℕ) (T : ℝ) :
    IntegrableOn (timeWord A B n T) (timeSimplex n T) volume := by
  have H : timeSimplex n T ⊆ univ.pi (fun _ => Icc 0 T) := fun _ h => by
    simp only [mem_pi,mem_univ,true_implies]
    intro i
    exact ⟨(h.2 i).1.le,(h.2 i).2.le⟩
  have hc : IsCompact (univ.pi fun _ : Fin n => Icc (0:ℝ) T) := isCompact_univ_pi fun _ => isCompact_Icc
  exact ((timeWord_cont A B n).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hc |>.mono_set H

theorem simplexTerm_zero (A B : Mat ι) (T : ℝ) : simplexTerm A B 0 T = matExp A T := by
  have E : timeSimplex 0 T = univ := by ext x; simp [timeSimplex,StrictMono]
  have hv : volume (univ : Set (Times 0)) = 1 := by
    rw [show (volume : Measure (Times 0)) = Measure.pi (fun _ => volume) by rfl,Measure.pi_univ]
    simp
  rw [simplexTerm,E]
  change (∫ _ : Times 0 in univ, matExp A T) = _
  rw [Measure.restrict_univ,MeasureTheory.integral_const, measureReal_def,hv,ENNReal.toReal_one,one_smul]

theorem simplexTerm_recursive (A B : Mat ι) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    simplexTerm A B (n+1) T = ∫ t in 0..T, matExp A (T-t)*B*simplexTerm A B n t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have heP : MeasurePreserving e (volume : Measure (Times (n+1)))
      ((volume : Measure ℝ).prod (volume : Measure (Times n))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  let S : Set (ℝ × Times n) := {q | q.1 ∈ Ioo 0 T ∧ q.2 ∈ timeSimplex n q.1}
  have hS : timeSimplex (n+1) T = e ⁻¹' S := by
    ext x
    have h := simplex_last_equiv n T x
    change x ∈ timeSimplex (n+1) T ↔ x (Fin.last n) ∈ Ioo 0 T ∧ (e x).2 ∈ timeSimplex n (x (Fin.last n))
    rwa [last_fun]
  have hsMeas : MeasurableSet S := by
    have hs' : S = e '' timeSimplex (n+1) T := by rw [hS,e.image_preimage]
    rw [hs']
    exact e.measurableSet_image.mpr (simplex_measurable _ _)
  let f (q : ℝ × Times n) := matExp A (T-q.1)*B*timeWord A B n q.1 q.2
  have hF : timeWord A B (n+1) T = f ∘ e := by
    ext x i j
    change (matExp A (T-x (Fin.last n))*B*timeWord A B n (x (Fin.last n)) (Fin.init x)) i j =
      (matExp A (T-x (Fin.last n))*B*timeWord A B n (x (Fin.last n)) (e x).2) i j
    rw [last_fun]
  have hg : Integrable (S.indicator f) ((volume : Measure ℝ).prod (volume : Measure (Times n))) := by
    have hh := simplexTerm_integrable A B (n+1) T
    rw [hS,hF,← integrable_indicator_iff (e.measurable hsMeas)] at hh
    rw [← heP.map_eq]
    exact (e.measurableEmbedding.integrable_map_iff).mpr (by
      convert hh using 1)
  unfold simplexTerm at *
  rw [hS,hF,← MeasureTheory.integral_indicator (e.measurable hsMeas)]
  have hcomp : (e ⁻¹' S).indicator (f ∘ e) = (S.indicator f) ∘ e := by
    ext x i j
    by_cases hx : e x ∈ S <;> simp [hx]
  rw [hcomp]
  change (∫ x, S.indicator f (e x)) = _
  rw [heP.integral_comp' _,integral_prod _ hg]
  have hstrip (t : ℝ) : (∫ q : Times n, S.indicator f (t,q)) =
      (Ioo 0 T).indicator (fun t => matExp A (T-t)*B*
        (∫ q : Times n in timeSimplex n t, timeWord A B n t q)) t := by
    by_cases ht : t ∈ Ioo 0 T
    · rw [indicator_of_mem ht]
      have H : (fun q : Times n => S.indicator f (t,q)) =
          (timeSimplex n t).indicator (fun q => matExp A (T-t)*B*timeWord A B n t q) := by
        ext q i j
        by_cases hq : q ∈ timeSimplex n t <;> simp [S,f,hq,mem_Ioo.mp ht]
      rw [H,MeasureTheory.integral_indicator (simplex_measurable _ _)]
      let L : Mat ι →L[ℝ] Mat ι := ContinuousLinearMap.mul ℝ (Mat ι) (matExp A (T-t)*B)
      exact L.integral_comp_comm (simplexTerm_integrable A B n t)
    · have H : (fun q : Times n => S.indicator f (t,q)) = 0 := by
        ext q i j
        have hn : ¬ (0 < t ∧ t < T) := ht
        simp [S,hn]
      rw [H,indicator_of_notMem ht]
      exact integral_zero _ _
  simp_rw [hstrip]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hT]

end BoseTransfer
