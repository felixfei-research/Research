import ASEP1DGapCylinderDensityL1
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def gapFill (V:Finset ℤ) (x:V→ℕ):ℤ→ℕ:=fun i=>if h:i∈V then x ⟨i,h⟩ else 0
theorem gapFill_measurable (V:Finset ℤ):Measurable (gapFill V):=by
  apply measurable_pi_lambda
  intro i
  by_cases hi:i∈V
  · simpa [gapFill,hi] using (measurable_pi_apply (⟨i,hi⟩:V):Measurable (fun x:V→ℕ=>x ⟨i,hi⟩))
  · simpa [gapFill,hi] using (measurable_const:Measurable (fun _:V→ℕ=>0))
theorem gapCylinder_disjointIndep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V W:Finset ℤ) (hVW:Disjoint V W)
    (F G:(ℤ→ℕ)→ℝ) (hF:Measurable F) (hG:Measurable G) (hFV:gapCylinderSupport V F) (hGW:gapCylinderSupport W G):
    IndepFun F G (gapIntegerMeasure ρ hρ hρ1):=by
  let μ:=gapIntegerMeasure ρ hρ hρ1
  have hI:iIndepFun (fun i:ℤ=>fun g:ℤ→ℕ=>g i) μ:=by
    unfold μ gapIntegerMeasure
    exact iIndepFun_infinitePi (X:=fun _=>id) (fun _=>measurable_id)
  have H:=hI.indepFun_finset V W hVW (fun i=>measurable_pi_apply i)
  have E1:(F ∘ gapFill V ∘ (fun g:ℤ→ℕ=>fun i:V=>g i))=F:=by
    funext g
    apply hFV
    intro i hi
    simp [gapFill,hi]
  have E2:(G ∘ gapFill W ∘ (fun g:ℤ→ℕ=>fun i:W=>g i))=G:=by
    funext g
    apply hGW
    intro i hi
    simp [gapFill,hi]
  have E:=H.comp (hF.comp (gapFill_measurable V)) (hG.comp (gapFill_measurable W))
  rw [←E1,←E2]
  exact E
theorem indepFun_integral_mul_real {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (F G:α→ℝ)
    (hF:Measurable F) (hG:Measurable G) (h:IndepFun F G μ):
    (∫a,F a*G a∂μ)=(∫a,F a∂μ)*(∫a,G a∂μ):=by
  have E:=(indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp h
  have hP:Measurable (fun a:α=>(F a,G a)):=hF.prodMk hG
  have hM:Measurable (fun q:ℝ×ℝ=>q.1*q.2):=measurable_fst.mul measurable_snd
  rw [←integral_map hP.aemeasurable hM.stronglyMeasurable.aestronglyMeasurable,E,integral_prod_mul (fun x:ℝ=>x) (fun x:ℝ=>x)]
  rw [integral_map hF.aemeasurable (show Measurable (fun x:ℝ=>x) from measurable_id).stronglyMeasurable.aestronglyMeasurable,integral_map hG.aemeasurable (show Measurable (fun x:ℝ=>x) from measurable_id).stronglyMeasurable.aestronglyMeasurable]
#print axioms gapFill_measurable
#print axioms gapCylinder_disjointIndep
#print axioms indepFun_integral_mul_real
end
end ASEP1D
