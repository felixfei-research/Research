import ASEPActualDegreeOneSkewEdgeCycles
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualSkewTriangleFiniteEnergy (I:Finset ℕ) (u w:JointOrbitSeq) (a b c:ℕ→Site)
    (hab:∀i∈I,a i≠b i) (hac:∀i∈I,a i≠c i) (hbc:∀i∈I,b i≠c i)
    (U W:ℝ)
    (hP:(∑i∈I,(‖u (actualPalmSiteIndex (b i))-u (actualPalmSiteIndex (a i))‖^2+
      ‖u (actualPalmSiteIndex (c i))-u (actualPalmSiteIndex (b i))‖^2))≤U)
    (hG:(∑i∈I,(‖w (actualPalmSiteIndex (b i))-w (actualPalmSiteIndex (c i))‖^2+
      ‖w (actualPalmSiteIndex (b i))-w (actualPalmSiteIndex (a i))‖^2))≤W):
    ‖∑i∈I,actualDegreeOneBulkTriangleRaising (fun x=>u (actualPalmSiteIndex x)) (actualDegreeOnePairSum (fun x=>w (actualPalmSiteIndex x))) (a i) (b i) (c i)‖^2≤2*U*W:=by
  let f:=fun x=>u (actualPalmSiteIndex x)
  let g:=fun x=>w (actualPalmSiteIndex x)
  have h:=actualDegreeOneBulkTriangleFiniteCauchy I f (actualDegreeOnePairSum g) a b c
  have hh:(∑i∈I,(‖actualDegreeOnePairSum g {a i,b i}-actualDegreeOnePairSum g {a i,c i}‖^2+
      ‖actualDegreeOnePairSum g {b i,c i}-actualDegreeOnePairSum g {a i,c i}‖^2))=
    (∑i∈I,(‖g (b i)-g (c i)‖^2+‖g (b i)-g (a i)‖^2)):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [actualDegreeOnePairSumExact g _ _ (hab i hi),actualDegreeOnePairSumExact g _ _ (hac i hi),actualDegreeOnePairSumExact g _ _ (hbc i hi)]
    rw [show g (a i)+g (b i)-(g (a i)+g (c i))=g (b i)-g (c i) by ring,
      show g (b i)+g (c i)-(g (a i)+g (c i))=g (b i)-g (a i) by ring]
  rw [hh,mul_assoc] at h
  apply h.trans
  have hU:0≤U:=(Finset.sum_nonneg (fun _ _=>by positivity)).trans hP
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hP hG (Finset.sum_nonneg (fun _ _=>by positivity)) hU) (by norm_num)).trans_eq (by ring)

theorem actualSkewTrianglePathEnergy (I:Finset ℕ) (u:JointOrbitSeq) (a b c:ℕ→Site)
    (ha:Set.InjOn a I) (hc:Set.InjOn c I)
    (hac:∀i∈I,neighbor (a i) (c i)) (hcb:∀i∈I,neighbor (c i) (b i))
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤):
    let U:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal
    (∑i∈I,(‖u (actualPalmSiteIndex (b i))-u (actualPalmSiteIndex (a i))‖^2+
      ‖u (actualPalmSiteIndex (c i))-u (actualPalmSiteIndex (b i))‖^2))≤5*U ∧
    (∑i∈I,(‖u (actualPalmSiteIndex (b i))-u (actualPalmSiteIndex (c i))‖^2+
      ‖u (actualPalmSiteIndex (b i))-u (actualPalmSiteIndex (a i))‖^2))≤5*U:=by
  intro U
  have h1:=actualStripSingletonGradientReal I u a c ha hac hU
  have h2:=actualStripSingletonGradientReal I u c b hc hcb hU
  have hp:=actualStripFiniteSquarePath I (fun i=>u (actualPalmSiteIndex (a i))) (fun i=>u (actualPalmSiteIndex (c i))) (fun i=>u (actualPalmSiteIndex (b i)))
  have hrev (x y:ℕ→Site):(∑i∈I,‖u (actualPalmSiteIndex (x i))-u (actualPalmSiteIndex (y i))‖^2)=
      ∑i∈I,‖u (actualPalmSiteIndex (y i))-u (actualPalmSiteIndex (x i))‖^2:=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [norm_sub_rev]
  constructor <;> rw [Finset.sum_add_distrib]
  · rw [hrev b a];linarith
  · rw [hrev b c,hrev b a];linarith

theorem actualSkewTriangleStripEnergy (I:Finset ℕ) (u w:JointOrbitSeq) (a b c:ℕ→Site)
    (ha:Set.InjOn a I) (hc:Set.InjOn c I)
    (hab:∀i∈I,a i≠b i) (hac':∀i∈I,a i≠c i) (hbc:∀i∈I,b i≠c i)
    (hac:∀i∈I,neighbor (a i) (c i)) (hcb:∀i∈I,neighbor (c i) (b i))
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hW:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≠⊤):
    ‖∑i∈I,actualDegreeOneBulkTriangleRaising (fun x=>u (actualPalmSiteIndex x)) (actualDegreeOnePairSum (fun x=>w (actualPalmSiteIndex x))) (a i) (b i) (c i)‖^2≤
      50*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal:=by
  have h:=actualSkewTriangleFiniteEnergy I u w a b c hab hac' hbc _ _
    (actualSkewTrianglePathEnergy I u a b c ha hc hac hcb hU).1
    (actualSkewTrianglePathEnergy I w a b c ha hc hac hcb hW).2
  exact h.trans_eq (by ring)

#print axioms actualSkewTriangleStripEnergy
end
end ASEPTwoPin
