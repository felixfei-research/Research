import NashPad

noncomputable section
namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal Topology

abbrev edgeLeft {n : ℕ} (e : LocalEdge n) := e.val.1
abbrev edgeRight {n : ℕ} (e : LocalEdge n) := e.val.2

def standardMean {n : ℕ} (α β : ℝ) (e : LocalEdge n) : ℝ := 2*β*(edgeDistance e)^(-α/2)

theorem plantedLaw_eq {n : ℕ} (α β : ℝ) (x : Spin (Fin n)) :
    plantedObservationLaw edgeLeft edgeRight (standardMean α β) x = gaussianVector (blockMean α β x) := by
  unfold plantedObservationLaw
  congr 1
  funext e
  unfold standardMean blockMean pair
  ring

theorem integral_square_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Set Ω) (hD : MeasurableSet D) {q a : ℝ} (ha : 0≤a)
    (hq0 : 0≤q) (hq : μ D ≤ ENNReal.ofReal q) (f : Ω → ℝ) (hf : Integrable f μ)
    (hn : ∀ y, 0≤f y) (hgood : ∀ y ∉ D, a≤f y) :
    a*(1-q) ≤ ∫ y, f y ∂μ := by
  have H := integral_mono ((integrable_const a).indicator hD.compl) hf
    (fun y => by by_cases hy : y ∈ D <;> simp [Set.indicator,hy,hn,hgood])
  rw [integral_indicator hD.compl, setIntegral_const,smul_eq_mul] at H
  rw [measureReal_compl hD,measureReal_univ_eq_one] at H
  have Q := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  have q0 : μ.real D ≤ q := by simpa [measureReal_def,ENNReal.toReal_ofReal hq0] using Q
  have Q' : a*(1-q) ≤ (1-μ.real D)*a := by
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_right (by linarith) ha
  exact Q'.trans H

end NishimoriOrder

namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal Topology

def targetOverlap : ℝ := ((1-2/32)^2)/4

theorem overlap_abs_le {n : ℕ} (a x : Spin (Fin n)) : |overlap a x|≤n := by
  unfold overlap
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])

theorem normalizedSquare_le {v n : ℕ} (hv : v≤n) (hn : 0<n) (x a : Spin (Fin v)) :
    |(overlap a x/(n:ℝ))^2|≤1 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [abs_pow,abs_div,abs_of_pos hn']
  apply pow_le_one₀ (by positivity)
  apply (div_le_iff₀ hn').mpr
  simpa using (overlap_abs_le a x).trans (by exact_mod_cast hv)

theorem normalizedSquare_good {v n : ℕ} (hn : 0<n) (hv : n≤2*v) {σ : ℝ}
    (hs : 15/16≤σ) {x a : Spin (Fin v)} (hg : (v:ℝ)*σ≤|overlap a x|) :
    targetOverlap ≤ (overlap a x/(n:ℝ))^2 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hv' : (n:ℝ)≤2*(v:ℝ) := by exact_mod_cast hv
  have HS : (15/32:ℝ) ≤ |overlap a x/(n:ℝ)| := by
    rw [abs_div,abs_of_pos hn']
    apply (le_div_iff₀ hn').mpr
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg v : (0:ℝ)≤v)]
  unfold targetOverlap
  have P := pow_le_pow_left₀ (show 0≤(15/32:ℝ) by norm_num) HS 2
  rw [sq_abs] at P
  convert P using 1 <;> norm_num

theorem actual_volume_overlap {α β : ℝ} (ha : 0≤α) (hb : 0≤β)
    (h : ∀ j, neededTailLog j ≤ β^2*edgeScale α j)
    (n k : ℕ) (hn : 0<n) (hlo : length k≤n) (hhi : n<length (k+1)) :
    ∃ est : (LocalEdge n → ℝ) → Spin (Fin n), Measurable est ∧
      targetOverlap*(1-slack k) ≤ averageOverlapSquare edgeLeft edgeRight (standardMean α β) est := by
  let b := n/length k
  let v := b*length k
  obtain ⟨hb0,hb1,hv,hnv⟩ := quotient_size hlo hhi
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let a := partialEstimator α k b
  have haM : Measurable a := partialEstimator_measurable α k b
  let pe (z : Bool) := padEstimate hv z a
  have hpe (z : Bool) : Measurable (pe z) := padEstimate_measurable hv z haM
  let μ (x : Spin (Fin n)) := plantedObservationLaw edgeLeft edgeRight (standardMean α β) x
  let F (x : Spin (Fin n)) (y : LocalEdge n → ℝ) : ℝ :=
    (overlap (a (y ∘ prefixEdge hv)) (x ∘ Fin.castLE hv)/(n:ℝ))^2
  let G (z : Bool) (x : Spin (Fin n)) (y : LocalEdge n → ℝ) : ℝ :=
    (overlap (pe z y) x/(n:ℝ))^2
  have haR : Measurable (fun y : LocalEdge n → ℝ => a (y ∘ prefixEdge hv)) :=
    haM.comp (measurable_pi_lambda _ fun e => measurable_pi_apply (prefixEdge hv e))
  have iF (x : Spin (Fin n)) : Integrable (F x) (μ x) :=
    plantedIntBound edgeLeft edgeRight (standardMean α β) x
      ((measurable_of_finite (fun A => (overlap A (x ∘ Fin.castLE hv)/(n:ℝ))^2)).comp haR)
      (B:=1) (fun y => normalizedSquare_le hv hn _ _)
  have iG (z : Bool) (x : Spin (Fin n)) : Integrable (G z x) (μ x) :=
    plantedIntBound edgeLeft edgeRight (standardMean α β) x
      ((measurable_of_finite (fun A => (overlap A x/(n:ℝ))^2)).comp (hpe z))
      (B:=1) (fun y => normalizedSquare_le le_rfl hn _ _)
  have FLower (x : Spin (Fin n)) : targetOverlap*(1-slack k) ≤ ∫ y, F x y ∂μ x := by
    let D := blockFail (sigma (k+1)) a (x ∘ Fin.castLE hv)
    let R := fun y : LocalEdge n → ℝ => y ∘ prefixEdge hv
    have dM : MeasurableSet D := blockFail_measurable _ haM _
    have H := prefix_observation hv α β x
    have bnd : μ x (R ⁻¹' D) ≤ ENNReal.ofReal (slack k) := by
      have Z := Measure.map_apply (μ:=gaussianVector (blockMean α β x)) H.measurable dM
      rw [H.map_eq] at Z
      change plantedObservationLaw edgeLeft edgeRight (standardMean α β) x _ ≤ _
      rw [plantedLaw_eq,← Z]
      exact volume_round_bound k b ha hb hb0 hb1 h _
    apply integral_square_lower (μ x) (R ⁻¹' D) (dM.preimage H.measurable) (by norm_num [targetOverlap])
      (by unfold slack badProb; positivity) bnd (F x) (iF x) (fun _ => sq_nonneg _)
    intro y hy
    exact normalizedSquare_good hn hnv (sigma_bounds (k+1)).1 (le_of_not_gt hy)
  have HMean : targetOverlap*(1-slack k) ≤
      plantedMean edgeLeft edgeRight (standardMean α β) F := by
    unfold plantedMean
    have hc : (0:ℝ)<Fintype.card (Spin (Fin n)) := by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ => FLower x
  have MC := plantedMono edgeLeft edgeRight (standardMean α β) iF
    (fun x => ((iG true x).add (iG false x)).div_const 2)
    (F:=F) (G:=fun x y => (G true x y+G false x y)/2)
    (fun x y => pad_no_loss hv n (a (y ∘ prefixEdge hv)) x)
  have M : targetOverlap*(1-slack k) ≤
      (averageOverlapSquare edgeLeft edgeRight (standardMean α β) (pe true) +
      averageOverlapSquare edgeLeft edgeRight (standardMean α β) (pe false))/2 := by
    apply HMean.trans
    unfold plantedMean at MC
    have E (x : Spin (Fin n)) :
        (∫ y, (G true x y+G false x y)/2 ∂μ x) =
        ((∫ y, G true x y ∂μ x)+(∫ y, G false x y ∂μ x))/2 := by
      rw [integral_div,integral_add (iG true x) (iG false x)]
    change _ ≤ (∑ x : Spin (Fin n), ∫ y, (G true x y+G false x y)/2 ∂μ x)/(Fintype.card (Spin (Fin n)):ℝ) at MC
    simp_rw [E] at MC
    rw [← Finset.sum_div,Finset.sum_add_distrib] at MC
    unfold averageOverlapSquare plantedMean
    convert MC using 1
    · simp only [Fintype.card_fin]
      change ((∑ x : Spin (Fin n), ∫ y, G true x y ∂μ x)/(Fintype.card (Spin (Fin n)):ℝ) +
        (∑ x : Spin (Fin n), ∫ y, G false x y ∂μ x)/(Fintype.card (Spin (Fin n)):ℝ))/2 = _
      ring
  let goal := targetOverlap*(1-slack k)
  by_cases H : goal≤averageOverlapSquare edgeLeft edgeRight (standardMean α β) (pe true)
  · exact ⟨pe true,hpe true,H⟩
  · exact ⟨pe false,hpe false,by linarith [M]⟩

#print axioms actual_volume_overlap
end NishimoriOrder
