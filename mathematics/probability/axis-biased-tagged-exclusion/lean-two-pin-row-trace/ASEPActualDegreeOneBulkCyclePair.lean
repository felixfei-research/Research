import ASEPActualDegreeOneTagRaisingResidualCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneBulkEdgeRaising (f:Site→ℂ) (g:Finset Site→ℂ) (a b:Site):ℂ:=
  star (g {a,b})*(f b-f a)

theorem actualDegreeOneBulkEdgeRaisingReverse (f:Site→ℂ) (g:Finset Site→ℂ) (a b:Site):
    actualDegreeOneBulkEdgeRaising f g b a= -actualDegreeOneBulkEdgeRaising f g a b:=by
  unfold actualDegreeOneBulkEdgeRaising
  rw [show ({b,a}:Finset Site)={a,b} by ext x;simp [or_comm]]
  ring

def actualDegreeOneBulkTriangleRaising (f:Site→ℂ) (g:Finset Site→ℂ) (a b c:Site):ℂ:=
  actualDegreeOneBulkEdgeRaising f g a b+actualDegreeOneBulkEdgeRaising f g b c+actualDegreeOneBulkEdgeRaising f g c a

theorem actualDegreeOneBulkTriangleTestDifferences (f:Site→ℂ) (g:Finset Site→ℂ) (a b c:Site):
    actualDegreeOneBulkTriangleRaising f g a b c=
      star (g {a,b}-g {a,c})*(f b-f a)+star (g {b,c}-g {a,c})*(f c-f b):=by
  unfold actualDegreeOneBulkTriangleRaising actualDegreeOneBulkEdgeRaising
  rw [show ({c,a}:Finset Site)={a,c} by ext x;simp [or_comm]]
  rw [star_sub,star_sub]
  ring

def actualDegreeOneBulkPlaquetteRaising (f:Site→ℂ) (g:Finset Site→ℂ) (a b c d:Site):ℂ:=
  actualDegreeOneBulkEdgeRaising f g a b+actualDegreeOneBulkEdgeRaising f g b c+
    actualDegreeOneBulkEdgeRaising f g c d+actualDegreeOneBulkEdgeRaising f g d a

theorem actualDegreeOneBulkPlaquetteTestDifferences (f:Site→ℂ) (g:Finset Site→ℂ) (a b c d:Site):
    actualDegreeOneBulkPlaquetteRaising f g a b c d=
      star (g {a,b}-g {a,d})*(f b-f a)+star (g {b,c}-g {a,d})*(f c-f b)+star (g {c,d}-g {a,d})*(f d-f c):=by
  unfold actualDegreeOneBulkPlaquetteRaising actualDegreeOneBulkEdgeRaising
  rw [show ({d,a}:Finset Site)={a,d} by ext x;simp [or_comm]]
  rw [star_sub,star_sub,star_sub]
  ring

theorem actualDegreeOneBulkTriangleFiniteCauchy {ι:Type*} (I:Finset ι) (f:Site→ℂ) (g:Finset Site→ℂ) (a b c:ι→Site):
    ‖∑ i∈I,actualDegreeOneBulkTriangleRaising f g (a i) (b i) (c i)‖^2≤
      2*((∑ i∈I,(‖f (b i)-f (a i)‖^2+‖f (c i)-f (b i)‖^2)))*
        (∑ i∈I,(‖g {a i,b i}-g {a i,c i}‖^2+‖g {b i,c i}-g {a i,c i}‖^2)):=by
  let A:=fun i=>‖f (b i)-f (a i)‖
  let B:=fun i=>‖f (c i)-f (b i)‖
  let C:=fun i=>‖g {a i,b i}-g {a i,c i}‖
  let D:=fun i=>‖g {b i,c i}-g {a i,c i}‖
  have hterm (i:ι):‖actualDegreeOneBulkTriangleRaising f g (a i) (b i) (c i)‖≤C i*A i+D i*B i:=by
    rw [actualDegreeOneBulkTriangleTestDifferences]
    exact (norm_add_le _ _).trans_eq (by simp only [A,B,C,D,norm_mul,norm_star])
  have hnorm:= (norm_sum_le I _).trans (Finset.sum_le_sum fun i hi=>hterm i)
  rw [Finset.sum_add_distrib] at hnorm
  have hA:=Real.sum_mul_le_sqrt_mul_sqrt I C A
  have hB:=Real.sum_mul_le_sqrt_mul_sqrt I D B
  have hCA:0≤∑i∈I,C i^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hDB:0≤∑i∈I,D i^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hAB:0≤∑i∈I,A i^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hBB:0≤∑i∈I,B i^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have h:=hnorm.trans (add_le_add hA hB)
  have hsq:‖∑ i∈I,actualDegreeOneBulkTriangleRaising f g (a i) (b i) (c i)‖^2≤
    (Real.sqrt (∑ i∈I,C i^2)*Real.sqrt (∑ i∈I,A i^2)+Real.sqrt (∑ i∈I,D i^2)*Real.sqrt (∑ i∈I,B i^2))^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  apply hsq.trans
  have hM: (Real.sqrt (∑ i∈I,C i^2)*Real.sqrt (∑ i∈I,A i^2)+Real.sqrt (∑ i∈I,D i^2)*Real.sqrt (∑ i∈I,B i^2))^2≤
    2*((Real.sqrt (∑ i∈I,C i^2)*Real.sqrt (∑ i∈I,A i^2))^2+(Real.sqrt (∑ i∈I,D i^2)*Real.sqrt (∑ i∈I,B i^2))^2):=by nlinarith [sq_nonneg (Real.sqrt (∑ i∈I,C i^2)*Real.sqrt (∑ i∈I,A i^2)-Real.sqrt (∑ i∈I,D i^2)*Real.sqrt (∑ i∈I,B i^2))]
  apply hM.trans
  rw [mul_pow,mul_pow,Real.sq_sqrt hCA,Real.sq_sqrt hAB,Real.sq_sqrt hDB,Real.sq_sqrt hBB]
  change _≤2*((∑ i∈I,(A i^2+B i^2)))*((∑ i∈I,(C i^2+D i^2)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  nlinarith [mul_nonneg hCA hBB,mul_nonneg hDB hAB]

#print axioms actualDegreeOneBulkTriangleTestDifferences
#print axioms actualDegreeOneBulkPlaquetteTestDifferences
#print axioms actualDegreeOneBulkTriangleFiniteCauchy
end
end ASEPTwoPin
