import ASEPActualPalmContractionGeneratorDissipative
open Filter Topology Set MeasureTheory intervalIntegral
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmIntegralGeneratorGraph (P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2)
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0)):
    Submodule ℂ (GlobalCloudL2×GlobalCloudL2) where
  carrier:={z|∀t≥0,P t z.1-z.1=∫x in 0..t,P x z.2}
  zero_mem':=by intro t ht; simp
  add_mem':=by
    intro a b ha hb t ht
    have hi:∀u:GlobalCloudL2,IntervalIntegrable (fun x=>P x u) volume 0 t:=by
      intro u;apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le ht];exact (hCont u).mono (fun x hx=>hx.1)
    change P t (a.1+b.1)-(a.1+b.1)=∫x in 0..t,P x (a.2+b.2)
    simp_rw [map_add]
    rw [intervalIntegral.integral_add (hi a.2) (hi b.2),←ha t ht,←hb t ht]
    abel
  smul_mem':=by
    intro c a ha t ht
    change P t (c • a.1)-c • a.1=∫x in 0..t,P x (c • a.2)
    simp_rw [map_smul]
    rw [intervalIntegral.integral_smul,←ha t ht,smul_sub]

theorem actualPalmIntegralGeneratorGraph_mem (P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2)
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0)) (z:GlobalCloudL2×GlobalCloudL2):
    z∈actualPalmIntegralGeneratorGraph P hCont↔∀t≥0,P t z.1-z.1=∫x in 0..t,P x z.2:=Iff.rfl

theorem actualPalmIntegralSemigroupLipschitz (P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖)
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0)) (t:ℝ) (ht:0≤t):
    LipschitzWith (⟨t,ht⟩:NNReal) (fun u:GlobalCloudL2=>∫x in 0..t,P x u):=by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  have hi:∀w:GlobalCloudL2,IntervalIntegrable (fun x=>P x w) volume 0 t:=by
    intro w;apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le ht];exact (hCont w).mono (fun x hx=>hx.1)
  rw [←intervalIntegral.integral_sub (hi u) (hi v)]
  simp_rw [←map_sub]
  have hb:∀x∈uIoc (0:ℝ) t,‖P x (u-v)‖≤‖u-v‖:=by
    intro x hx;rw [uIoc_of_le ht] at hx;exact hP x hx.1.le _
  simpa [abs_of_nonneg ht,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem actualPalmIntegralGeneratorGraphClosed (P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖)
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0)):
    IsClosed (actualPalmIntegralGeneratorGraph P hCont:Set (GlobalCloudL2×GlobalCloudL2)):=by
  have he:(actualPalmIntegralGeneratorGraph P hCont:Set (GlobalCloudL2×GlobalCloudL2))=
      ⋂t:NNReal,{z|P (t:ℝ) z.1-z.1=∫x in 0..(t:ℝ),P x z.2}:=by
    ext z
    simp only [SetLike.mem_coe,actualPalmIntegralGeneratorGraph_mem,mem_iInter,mem_setOf_eq]
    constructor
    · intro h t;exact h t t.coe_nonneg
    · intro h t ht;exact h ⟨t,ht⟩
  rw [he]
  apply isClosed_iInter
  intro t
  exact isClosed_eq (((P (t:ℝ)).continuous.comp continuous_fst).sub continuous_fst)
    ((actualPalmIntegralSemigroupLipschitz P hP hCont t t.coe_nonneg).continuous.comp continuous_snd)

theorem actualPalmIntegralGeneratorGraphDerivative (P:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u))
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0)) (z:GlobalCloudL2×GlobalCloudL2):
    z∈actualPalmIntegralGeneratorGraph P hCont↔HasDerivWithinAt (fun x=>P x z.1) z.2 (Ici 0) 0:=by
  let Q:=fun t=>(P t).restrictScalars ℝ
  rw [actualPalmIntegralGeneratorGraph_mem]
  constructor
  · intro h
    exact actualPalmSemigroupIntegralGenerator Q hP0 hCont z.1 z.2 h
  · intro h t ht
    exact actualPalmSemigroupGeneratorIntegral Q hP hP0 hSem hCont z.1 z.2 h t ht

#print axioms actualPalmIntegralSemigroupLipschitz
#print axioms actualPalmIntegralGeneratorGraphClosed
#print axioms actualPalmIntegralGeneratorGraphDerivative
end
end ASEPTwoPin
