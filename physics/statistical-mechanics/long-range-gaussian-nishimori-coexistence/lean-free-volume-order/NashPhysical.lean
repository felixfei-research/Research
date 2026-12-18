import NashAllVolume

noncomputable section
namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal NNReal Topology

theorem edgeDistance_pos {n : ℕ} (e : LocalEdge n) : 0<edgeDistance e := by
  apply sub_pos.mpr
  exact_mod_cast e.property

def amplitude {n : ℕ} (α : ℝ) (e : LocalEdge n) := 2*(edgeDistance e)^(-α/2)

theorem amplitude_sq {n : ℕ} (α : ℝ) (e : LocalEdge n) :
    (amplitude α e)^2 = 4*(edgeDistance e)^(-α) := by
  unfold amplitude
  rw [mul_pow]
  have H : ((edgeDistance e)^(-α/2))^2 = (edgeDistance e)^(-α) := by
    rw [← Real.rpow_natCast ((edgeDistance e)^(-α/2)) 2,← Real.rpow_mul (edgeDistance_pos e).le]
    congr 1
    norm_num
  rw [H]
  norm_num

def physicalVariance {n : ℕ} (α : ℝ) (e : LocalEdge n) : ℝ≥0 :=
  ⟨4*(edgeDistance e)^(-α),mul_nonneg (by norm_num) (Real.rpow_nonneg (edgeDistance_pos e).le _)⟩

def physicalLaw (n : ℕ) (α β : ℝ) : Measure (LocalEdge n → ℝ) :=
  Measure.pi fun e => gaussianReal (β*physicalVariance α e) (physicalVariance α e)

instance (n : ℕ) (α β : ℝ) : IsProbabilityMeasure (physicalLaw n α β) := by
  unfold physicalLaw; infer_instance

def physicalGibbs {n : ℕ} (β : ℝ) (J : LocalEdge n → ℝ) (i j : Fin n) : ℝ :=
  gibbsPair edgeLeft edgeRight (fun _ => β) J i j

def physicalOrder (n : ℕ) (α β : ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, ∫ J, physicalGibbs β J i j ∂physicalLaw n α β)/(n:ℝ)^2

theorem physicalLaw_actual (n : ℕ) (α β : ℝ) :
    MeasurePreserving (fun y : LocalEdge n → ℝ => fun e => amplitude α e * y e)
      (gaussianVector (standardMean α β)) (physicalLaw n α β) := by
  have M (e : LocalEdge n) : Measurable (fun t : ℝ => amplitude α e*t) := measurable_id.const_mul _
  refine ⟨measurable_pi_lambda _ fun e => (M e).comp (measurable_pi_apply e),?_⟩
  unfold gaussianVector physicalLaw
  have (e : LocalEdge n) : IsProbabilityMeasure
      ((gaussianReal (standardMean α β e) 1).map (fun t => amplitude α e*t)) :=
    Measure.isProbabilityMeasure_map (M e).aemeasurable
  rw [Measure.pi_map_pi (f:=fun e t => amplitude α e*t) (fun e => (M e).aemeasurable)]
  congr 1
  funext e
  rw [gaussianReal_map_const_mul]
  have E : standardMean α β e = β*amplitude α e := by unfold standardMean amplitude; ring
  rw [E]
  have Q : (⟨(amplitude α e)^2,sq_nonneg _⟩:ℝ≥0) = physicalVariance α e :=
    NNReal.eq (amplitude_sq α e)
  rw [Q,mul_one]
  congr 1
  change amplitude α e * (β * amplitude α e) = β * (4*(edgeDistance e)^(-α))
  rw [← amplitude_sq α e]
  ring

theorem physical_gibbs_eq {n : ℕ} (α β : ℝ) (y : LocalEdge n → ℝ) (i j : Fin n) :
    physicalGibbs β (fun e => amplitude α e*y e) i j =
      gibbsPair edgeLeft edgeRight (standardMean α β) y i j := by
  have E (s : Spin (Fin n)) :
      energy edgeLeft edgeRight (fun _ => β) (fun e => amplitude α e*y e) s =
        energy edgeLeft edgeRight (standardMean α β) y s := by
    unfold energy
    apply Finset.sum_congr rfl
    intro e _
    unfold standardMean amplitude
    ring
  unfold physicalGibbs gibbsPair normalizer weight
  simp_rw [E]

theorem physical_average_eq (α β : ℝ) (n : ℕ) (hn : 0<n) :
    physicalOrder n α β = averageGibbs edgeLeft edgeRight (standardMean (n:=n) α β) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h : ∀ i j : Fin n, (∫ y, physicalGibbs β y i j ∂physicalLaw n α β) =
      ∫ y, gibbsPair edgeLeft edgeRight (standardMean α β) y i j ∂gaussianVector (standardMean α β) := by
    intro i j
    have H := physicalLaw_actual n α β
    have hG : Measurable (fun y => physicalGibbs β y i j) :=
      gibbsPair_measurable edgeLeft edgeRight (fun _ => β) i j
    rw [← H.map_eq,integral_map H.measurable.aemeasurable hG.aestronglyMeasurable]
    simp only [Function.comp_apply,physical_gibbs_eq]
  simp only [physicalOrder,averageGibbs,h,Fintype.card_fin]

#print axioms physical_average_eq
end NishimoriOrder
