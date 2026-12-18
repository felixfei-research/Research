import NashBudget

noncomputable section
namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

abbrev Past (b l : ℕ) := Fin b → LocalEdge l → ℝ
abbrev Fresh (b l : ℕ) := LocalEdge b → Fin l × Fin l → ℝ

def splitSample {b l : ℕ} (y : SplitEdge b l → ℝ) : Past b l × Fresh b l :=
  (fun i e => y (.inl (i,e)), fun i e => y (.inr (i,e)))

def pastLaw {b l : ℕ} (m : SplitEdge b l → ℝ) : Measure (Past b l) :=
  Measure.pi fun i => gaussianVector (fun e => m (.inl (i,e)))

def freshLaw {b l : ℕ} (m : SplitEdge b l → ℝ) : Measure (Fresh b l) :=
  Measure.pi fun i => gaussianVector (fun e => m (.inr (i,e)))

instance {b l : ℕ} (m : SplitEdge b l → ℝ) : IsProbabilityMeasure (pastLaw m) := by
  unfold pastLaw; infer_instance

instance {b l : ℕ} (m : SplitEdge b l → ℝ) : IsProbabilityMeasure (freshLaw m) := by
  unfold freshLaw; infer_instance

theorem splitSample_actual {b l : ℕ} (m : SplitEdge b l → ℝ) :
    MeasurePreserving splitSample (gaussianVector m) ((pastLaw m).prod (freshLaw m)) := by
  have H := MeasureTheory.measurePreserving_sumPiEquivProdPi (X:=fun _ : SplitEdge b l => ℝ)
    (fun e => gaussianReal (m e) 1)
  have U := gaussian_children_actual (fun x : Fin b × LocalEdge l => m (Sum.inl x))
  have V := gaussian_children_actual (fun x : LocalEdge b × (Fin l × Fin l) => m (Sum.inr x))
  have P : MeasurePreserving (Prod.map
      (fun y : Fin b × LocalEdge l → ℝ => fun i j => y (i,j))
      (fun y : LocalEdge b × (Fin l × Fin l) → ℝ => fun i j => y (i,j)))
      ((gaussianVector (m ∘ Sum.inl)).prod (gaussianVector (m ∘ Sum.inr)))
      ((pastLaw m).prod (freshLaw m)) := by
    refine ⟨U.measurable.prodMap V.measurable,?_⟩
    rw [← Measure.map_prod_map _ _ U.measurable V.measurable]
    change (Measure.map _ (gaussianVector (fun x => m (.inl x)))).prod (Measure.map _ (gaussianVector (fun x => m (.inr x)))) = _
    rw [U.map_eq,V.map_eq]
    rfl
  exact P.comp H

theorem singleFresh_actual {b l : ℕ} (m : SplitEdge b l → ℝ) (i : LocalEdge b) :
    MeasurePreserving (fun w : Past b l × Fresh b l => (w.1,w.2 i))
      ((pastLaw m).prod (freshLaw m))
      ((pastLaw m).prod (gaussianVector (fun e => m (.inr (i,e))))) := by
  have h := measurePreserving_eval (fun j : LocalEdge b => gaussianVector (fun e => m (.inr (j,e)))) i
  refine ⟨measurable_fst.prodMk (h.measurable.comp measurable_snd),?_⟩
  change Measure.map (Prod.map id (Function.eval i)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id h.measurable,Measure.map_id]
  exact congrArg ((pastLaw m).prod) h.map_eq

#print axioms splitSample_actual
#print axioms singleFresh_actual
end NishimoriOrder

namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

theorem many_bad_actual {b l : ℕ} (m : SplitEdge b l → ℝ)
    (D : Fin b → Set (LocalEdge l → ℝ)) (hD : ∀ i, MeasurableSet (D i))
    (q : ℝ≥0∞) (hq : ∀ i, gaussianVector (fun e => m (.inl (i,e))) (D i) ≤ q)
    (t : ℕ) :
    (pastLaw m) {x | t ≤ (Finset.univ.filter
      (fun i => @decide (x i ∈ D i) (Classical.propDecidable _) = true)).card} ≤ ((b:ℝ≥0∞)*q)^t := by
  classical
  let M (i : Fin b) := gaussianVector (fun e => m (.inl (i,e)))
  have HI : iIndepFun (fun i x => x i) (pastLaw m) :=
    iIndepFun_pi (μ:=M) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have H : iIndepSet (fun i => (Function.eval i) ⁻¹' D i) (pastLaw m) := by
    rw [iIndepSet_iff_meas_biInter (fun i => measurable_pi_apply i (hD i))]
    intro s
    exact HI.measure_inter_preimage_eq_mul s (fun i _ => hD i)
  have HE (i : Fin b) : (pastLaw m) ((Function.eval i) ⁻¹' D i) ≤ q := by
    rw [← Measure.map_apply (measurable_pi_apply i) (hD i)]
    change (Measure.map (Function.eval i) (Measure.pi M)) (D i) ≤ q
    rw [(measurePreserving_eval M i).map_eq]
    exact hq i
  have B := many_bad_bound (fun i => (Function.eval i) ⁻¹' D i) H q HE t
  convert B using 2
  · congr 1
    ext x
    simp [Set.mem_preimage]
  · simp

#print axioms many_bad_actual
end NishimoriOrder
