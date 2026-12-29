import ASEPActualDegreeOneSkewTriangleEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option linter.unusedSimpArgs false

theorem actualSkewPlaquetteStripEnergy (I:Finset ℕ) (u w:JointOrbitSeq) (a b c d:ℕ→Site)
    (ha:Set.InjOn a I) (hb:Set.InjOn b I) (hc:Set.InjOn c I)
    (hab:∀i∈I,neighbor (a i) (b i)) (hbc:∀i∈I,neighbor (b i) (c i)) (hcd:∀i∈I,neighbor (c i) (d i))
    (had:∀i∈I,a i≠d i)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hW:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≠⊤):
    ‖∑i∈I,actualDegreeOneBulkPlaquetteRaising (fun x=>u (actualPalmSiteIndex x)) (actualDegreeOnePairSum (fun x=>w (actualPalmSiteIndex x))) (a i) (b i) (c i) (d i)‖^2≤
      108*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal:=by
  let U:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal
  let W:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal
  let f:=fun x=>u (actualPalmSiteIndex x)
  let g:=fun x=>w (actualPalmSiteIndex x)
  have hp1:(∑i∈I,‖f (a i)-f (b i)‖^2)≤U:=actualStripSingletonGradientReal I u a b ha hab hU
  have hp2:(∑i∈I,‖f (b i)-f (c i)‖^2)≤U:=actualStripSingletonGradientReal I u b c hb hbc hU
  have hp3:(∑i∈I,‖f (c i)-f (d i)‖^2)≤U:=actualStripSingletonGradientReal I u c d hc hcd hU
  have hq1:(∑i∈I,‖g (a i)-g (b i)‖^2)≤W:=actualStripSingletonGradientReal I w a b ha hab hW
  have hq2:(∑i∈I,‖g (b i)-g (c i)‖^2)≤W:=actualStripSingletonGradientReal I w b c hb hbc hW
  have hq3:(∑i∈I,‖g (c i)-g (d i)‖^2)≤W:=actualStripSingletonGradientReal I w c d hc hcd hW
  have hrev (f:Site→ℂ) (x y:ℕ→Site):(∑i∈I,‖f (x i)-f (y i)‖^2)=∑i∈I,‖f (y i)-f (x i)‖^2:=by
    apply Finset.sum_congr rfl;intro i hi;rw [norm_sub_rev]
  have hP:(∑i∈I,(‖f (b i)-f (a i)‖^2+‖f (c i)-f (b i)‖^2+‖f (d i)-f (c i)‖^2))≤3*U:=by
    simp only [Finset.sum_add_distrib]
    rw [hrev f b a,hrev f c b,hrev f d c]
    linarith
  have h1:=actualStripFiniteSquarePath I (g∘b) (g∘c) (g∘d)
  have h2:=actualStripFiniteSquarePath I (fun i=>g (b i)+g (c i)) (fun i=>g (a i)+g (c i)) (fun i=>g (a i)+g (d i))
  have h3:=actualStripFiniteSquarePath I (g∘a) (g∘b) (g∘c)
  simp only [Function.comp_apply] at h1 h3
  simp_rw [show ∀i,g (b i)+g (c i)-(g (a i)+g (c i))=g (b i)-g (a i) from fun i=>by ring,
    show ∀i,g (a i)+g (c i)-(g (a i)+g (d i))=g (c i)-g (d i) from fun i=>by ring] at h2
  rw [hrev g b a] at h2
  have hG:(∑i∈I,(‖actualDegreeOnePairSum g {a i,b i}-actualDegreeOnePairSum g {a i,d i}‖^2+
    ‖actualDegreeOnePairSum g {b i,c i}-actualDegreeOnePairSum g {a i,d i}‖^2+
    ‖actualDegreeOnePairSum g {c i,d i}-actualDegreeOnePairSum g {a i,d i}‖^2))≤12*W:=by
    have hn(x y:Site)(h:neighbor x y):x≠y:=by intro he;subst y;simp [neighbor] at h
    have hh:(∑i∈I,(‖actualDegreeOnePairSum g {a i,b i}-actualDegreeOnePairSum g {a i,d i}‖^2+
      ‖actualDegreeOnePairSum g {b i,c i}-actualDegreeOnePairSum g {a i,d i}‖^2+
      ‖actualDegreeOnePairSum g {c i,d i}-actualDegreeOnePairSum g {a i,d i}‖^2))=
      ∑i∈I,(‖g (b i)-g (d i)‖^2+‖g (b i)+g (c i)-(g (a i)+g (d i))‖^2+‖g (c i)-g (a i)‖^2):=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [actualDegreeOnePairSumExact g _ _ (hn _ _ (hab i hi)),actualDegreeOnePairSumExact g _ _ (had i hi),
        actualDegreeOnePairSumExact g _ _ (hn _ _ (hbc i hi)),actualDegreeOnePairSumExact g _ _ (hn _ _ (hcd i hi))]
      rw [show g (a i)+g (b i)-(g (a i)+g (d i))=g (b i)-g (d i) by ring,
        show g (c i)+g (d i)-(g (a i)+g (d i))=g (c i)-g (a i) by ring]
    rw [hh]
    simp only [Finset.sum_add_distrib]
    rw [hrev g c a]
    linarith
  have h:=actualDegreeOneBulkPlaquetteFiniteCauchy I f (actualDegreeOnePairSum g) a b c d
  rw [mul_assoc] at h
  apply h.trans
  change _≤108*U*W
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hP hG (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)) (by norm_num)).trans_eq (by ring)

#print axioms actualSkewPlaquetteStripEnergy
end
end ASEPTwoPin
