import ASEPActualDegreeOneBulkStripTriangleBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneBulkPlaquetteFiniteCauchy {ι:Type*} (I:Finset ι) (f:Site→ℂ) (g:Finset Site→ℂ) (a b c d:ι→Site):
    ‖∑ i∈I,actualDegreeOneBulkPlaquetteRaising f g (a i) (b i) (c i) (d i)‖^2≤
      3*((∑ i∈I,(‖f (b i)-f (a i)‖^2+‖f (c i)-f (b i)‖^2+‖f (d i)-f (c i)‖^2)))*
        (∑ i∈I,(‖g {a i,b i}-g {a i,d i}‖^2+‖g {b i,c i}-g {a i,d i}‖^2+‖g {c i,d i}-g {a i,d i}‖^2)):=by
  let A:=fun i=>‖f (b i)-f (a i)‖
  let B:=fun i=>‖f (c i)-f (b i)‖
  let C:=fun i=>‖f (d i)-f (c i)‖
  let X:=fun i=>‖g {a i,b i}-g {a i,d i}‖
  let Y:=fun i=>‖g {b i,c i}-g {a i,d i}‖
  let Z:=fun i=>‖g {c i,d i}-g {a i,d i}‖
  have hterm (i:ι):‖actualDegreeOneBulkPlaquetteRaising f g (a i) (b i) (c i) (d i)‖≤X i*A i+Y i*B i+Z i*C i:=by
    rw [actualDegreeOneBulkPlaquetteTestDifferences]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by simp only [X,Y,A,B,norm_mul,norm_star])) (by simp only [Z,C,norm_mul,norm_star]; exact le_rfl))
  have hnorm:= (norm_sum_le I _).trans (Finset.sum_le_sum fun i hi=>hterm i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hnorm
  have hA:=Real.sum_mul_le_sqrt_mul_sqrt I X A
  have hB:=Real.sum_mul_le_sqrt_mul_sqrt I Y B
  have hC:=Real.sum_mul_le_sqrt_mul_sqrt I Z C
  have h:=hnorm.trans (add_le_add (add_le_add hA hB) hC)
  have hsq:‖∑ i∈I,actualDegreeOneBulkPlaquetteRaising f g (a i) (b i) (c i) (d i)‖^2≤
    (Real.sqrt (∑ i∈I,X i^2)*Real.sqrt (∑ i∈I,A i^2)+Real.sqrt (∑ i∈I,Y i^2)*Real.sqrt (∑ i∈I,B i^2)+Real.sqrt (∑ i∈I,Z i^2)*Real.sqrt (∑ i∈I,C i^2))^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  apply hsq.trans
  let x:=Real.sqrt (∑ i∈I,X i^2)*Real.sqrt (∑ i∈I,A i^2)
  let y:=Real.sqrt (∑ i∈I,Y i^2)*Real.sqrt (∑ i∈I,B i^2)
  let z:=Real.sqrt (∑ i∈I,Z i^2)*Real.sqrt (∑ i∈I,C i^2)
  have hm:(x+y+z)^2≤3*(x^2+y^2+z^2):=by nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  apply hm.trans
  dsimp only [x,y,z]
  simp only [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  change _≤3*((∑i∈I,(A i^2+B i^2+C i^2)))*(∑i∈I,(X i^2+Y i^2+Z i^2))
  simp only [Finset.sum_add_distrib]
  have hnn (F:ι→ℝ):0≤∑i∈I,F i^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith [mul_nonneg (hnn X) (hnn B),mul_nonneg (hnn X) (hnn C),mul_nonneg (hnn Y) (hnn A),mul_nonneg (hnn Y) (hnn C),mul_nonneg (hnn Z) (hnn A),mul_nonneg (hnn Z) (hnn B)]

#print axioms actualDegreeOneBulkPlaquetteFiniteCauchy
end
end ASEPTwoPin
