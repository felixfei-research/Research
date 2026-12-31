import OseenActualInteriorTestCutoff
open MeasureTheory Filter Set Metric Function
set_option maxHeartbeats 2000000
noncomputable section
namespace OseenStability
open OseenRecovery
def differenceField (u w:V→V) (x:V):V:=u x-w x
def differenceJet (J K:V→M) (x:V):M:=J x-K x

theorem difference_components_L2 (u w:V→V) (J K:V→M)
    (hu:H1Data u J) (hw:H1Data w K)
    (hum:∀ i,Measurable (fun x=>u x i)) (hwm:∀ i,Measurable (fun x=>w x i))
    (hJm:∀ i j,Measurable (fun x=>J x i j)) (hKm:∀ i j,Measurable (fun x=>K x i j))
    (hv0:∀ x∉Ball,u x=w x) (hG0:∀ x∉Ball,J x=K x):
    (∀ i,L2mem (fun x=>differenceField u w x i)) ∧
    (∀ i j,L2mem (fun x=>differenceJet J K x i j)) := by
  obtain ⟨hv,hG⟩:=distanceIntegrabilities u w J K hu.1 hw.1 hu.2.1 hw.2.1 hum hwm hJm hKm
  have hvi:Integrable (fieldDistanceDensity u w):=supportedWholeIntegrable _ hv
    (Eventually.of_forall (fun x hx=>by simp [fieldDistanceDensity,hv0 x hx,vdot]))
  have hGi:Integrable (gradientDistanceDensity J K):=supportedWholeIntegrable _ hG
    (Eventually.of_forall (fun x hx=>by simp [gradientDistanceDensity,hG0 x hx,frobSq,vdot]))
  constructor
  · intro i
    have hm:Measurable (fun x=>differenceField u w x i):=(hum i).sub (hwm i)
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    apply hvi.mono (hm.pow_const (2:ℕ)).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply le_trans _ (le_abs_self _)
    fin_cases i <;> unfold differenceField fieldDistanceDensity vdot <;> simp only [Pi.sub_apply,Fin.reduceFinMk] <;>
      nlinarith only [sq_nonneg (u x 0-w x 0),sq_nonneg (u x 1-w x 1),sq_nonneg (u x 2-w x 2)]
  · intro i j
    have hm:Measurable (fun x=>differenceJet J K x i j):=(hJm i j).sub (hKm i j)
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    apply hGi.mono (hm.pow_const (2:ℕ)).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply le_trans _ (le_abs_self _)
    fin_cases i <;> fin_cases j <;> unfold differenceJet gradientDistanceDensity frobSq vdot <;>
      simp only [Pi.sub_apply,Fin.reduceFinMk] <;>
      nlinarith only [sq_nonneg (J x 0 0-K x 0 0),sq_nonneg (J x 0 1-K x 0 1),sq_nonneg (J x 0 2-K x 0 2),
      sq_nonneg (J x 1 0-K x 1 0),sq_nonneg (J x 1 1-K x 1 1),sq_nonneg (J x 1 2-K x 1 2),
      sq_nonneg (J x 2 0-K x 2 0),sq_nonneg (J x 2 1-K x 2 1),sq_nonneg (J x 2 2-K x 2 2)]

theorem H1Data_component (u:V→V) (J:V→M) (hu:H1Data u J)
    (hm:∀ i,Measurable (fun x=>u x i)) (hJm:∀ i j,Measurable (fun x=>J x i j)):
    (∀ i,MemLp (fun x=>u x i) 2 (volume.restrict Ball)) ∧
    (∀ i j,MemLp (fun x=>J x i j) 2 (volume.restrict Ball)) := by
  constructor
  · intro i
    apply (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).2
    apply Integrable.mono hu.1 ((hm i).pow_const (2:ℕ)).aestronglyMeasurable
    apply Eventually.of_forall;intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply le_trans _ (le_abs_self _)
    fin_cases i <;> unfold vdot <;> simp only [Fin.reduceFinMk] <;>
      nlinarith only [sq_nonneg (u x 0),sq_nonneg (u x 1),sq_nonneg (u x 2)]
  · intro i j
    apply (memLp_two_iff_integrable_sq (hJm i j).aestronglyMeasurable).2
    apply Integrable.mono hu.2.1 ((hJm i j).pow_const (2:ℕ)).aestronglyMeasurable
    apply Eventually.of_forall;intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply le_trans _ (le_abs_self _)
    fin_cases i <;> fin_cases j <;> unfold frobSq vdot <;> simp only [Fin.reduceFinMk] <;>
      nlinarith only [sq_nonneg (J x 0 0),sq_nonneg (J x 0 1),sq_nonneg (J x 0 2),sq_nonneg (J x 1 0),sq_nonneg (J x 1 1),
      sq_nonneg (J x 1 2),sq_nonneg (J x 2 0),sq_nonneg (J x 2 1),sq_nonneg (J x 2 2)]
#print axioms difference_components_L2
#print axioms H1Data_component
end OseenStability
