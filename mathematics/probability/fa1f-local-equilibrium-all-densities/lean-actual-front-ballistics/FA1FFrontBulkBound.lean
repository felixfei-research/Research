import FA1FFrontBulkGrowth
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

private lemma kl_ge_zero (a b : Bool → ℝ) (ha : ∀ s,0<a s) (hb : ∀ s,0<b s)
    (aSum : ∑ s,a s = 1) (bSum : ∑ s,b s = 1) : 0 ≤ FA1F.KL a b := by
  unfold FA1F.KL
  have h (s) : a s-b s ≤ a s*Real.log (a s/b s) := by
    have H := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos (ha s) (hb s))) (ha s).le
    convert H using 1
    field_simp [(ha s).ne']
    <;> ring
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => h s)
  rwa [Finset.sum_sub_distrib,aSum,bSum,sub_self] at H

private lemma KL_upper (a b : Bool → ℝ) (ha : ∀ s,0<a s) (hb : ∀ s,0<b s)
    (aSum : ∑ s,a s = 1) {C : ℝ} (H : ∀ s,-Real.log (b s)≤C) :
    FA1F.KL a b ≤ C := by
  unfold FA1F.KL
  have h1 (s) : a s≤1 := by
    rw [← aSum]
    exact Finset.single_le_sum (fun s _ => (ha s).le) (Finset.mem_univ _)
  calc
    _ ≤ ∑ s : Bool, a s * C := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (ha s).le
      rw [Real.log_div (ha s).ne' (hb s).ne']
      have H0 := Real.log_nonpos (ha s).le (h1 s)
      linarith [H s]
    _ = _ := by rw [← Finset.sum_mul,aSum,one_mul]

lemma shiftJ_nonneg (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    0≤FA1F.J (actualR m ρ) (actualT m ρ) (1-q) q := by
  unfold FA1F.J
  apply Finset.sum_nonneg
  intro u _
  exact flowEntropy_nonneg
    (FA1F.mass_pos _ (fun u s => mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _)) u)
    (FA1F.mass_pos _ (fun u s => mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _)) u)

lemma shiftCross_nonneg (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    0≤FA1F.crossIncrement (actualR m ρ) (actualT m ρ) (1-q) := by
  unfold FA1F.crossIncrement
  apply Finset.sum_nonneg
  intro u _
  have hR (u s) : 0<actualR m ρ u s := prefixLaw_pos _ hq hQ ρ hρ _
  have hT (u s) : 0<actualT m ρ u s := prefixLaw_pos _ hq hQ ρ hρ _
  exact mul_nonneg
    (FA1F.mass_pos _ (fun u s => mul_pos (sub_pos.mpr hQ) (hT u s)) u).le
    (kl_ge_zero _ _ (fun s => div_pos (hT u s) (FA1F.mass_pos _ hT u))
      (fun s => div_pos (hR u s) (FA1F.mass_pos _ hR u)) (FA1F.cond_sum _ hT u)
      (FA1F.cond_sum _ hR u))

lemma actualR_entropy_nonneg (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    0≤FA1F.entropyIncrement (actualR m ρ) (proposalWeight q) := by
  unfold FA1F.entropyIncrement
  apply Finset.sum_nonneg
  intro u _
  have hR (u s) : 0<actualR m ρ u s := prefixLaw_pos _ hq hQ ρ hρ _
  exact mul_nonneg (FA1F.mass_pos _ hR u).le
    (kl_ge_zero _ _ (fun s => div_pos (hR u s) (FA1F.mass_pos _ hR u))
      (fun s => by cases s <;> simp [proposalWeight,hq,sub_pos.mpr hQ])
      (FA1F.cond_sum _ hR u) (by simp [Fintype.sum_bool,proposalWeight]))

lemma actualT_entropy_upper (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    FA1F.entropyIncrement (actualT m ρ) (proposalWeight q) ≤
      max (-Real.log q) (-Real.log (1-q)) := by
  let C := max (-Real.log q) (-Real.log (1-q))
  have h0 : 0≤C := le_trans (neg_nonneg.mpr (Real.log_nonpos hq.le hQ.le)) (le_max_left _ _)
  have hT (u s) : 0<actualT m ρ u s := prefixLaw_pos _ hq hQ ρ hρ _
  unfold FA1F.entropyIncrement
  calc
    _ ≤ ∑ u : FiniteState m, FA1F.mass (actualT m ρ) u * C := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (FA1F.mass_pos _ hT u).le
      apply KL_upper _ _ (fun s => div_pos (hT u s) (FA1F.mass_pos _ hT u))
        (fun s => by cases s <;> simp [proposalWeight,hq,sub_pos.mpr hQ])
        (FA1F.cond_sum _ hT u)
      intro s
      cases s
      · exact le_max_right _ _
      · exact le_max_left _ _
    _ ≤ C := by
      rw [← Finset.sum_mul, actualT_mass]
      have HW : (∫ x, (if x 0 then 1 else 0 : ℝ) ∂ρ) ≤ 1 := by
        have HI : Integrable (fun x : State => if x 0 then (1:ℝ) else 0) ρ := by
          apply integrable_prefix (m:=1) _ ρ
          intro x y h
          dsimp only
          rw [h 0 (by decide : 0<1)]
        simpa using integral_mono HI (integrable_const (1:ℝ)) (fun x => by
          change (if x 0 then (1:ℝ) else 0) ≤ 1
          split <;> norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right HW h0

lemma actualEndpointImbalance_le_one (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] :
    actualEndpointImbalance m q ρ ≤ 1 := by
  have H := actualR_normalized m ρ
  simp only [FA1F.mass,actualR,Fintype.sum_bool] at H
  rw [← H]
  apply Finset.sum_le_sum
  intro u _
  have ha := mul_nonneg hq.le (physicalEdgeMass_nonneg m ρ u false)
  have hb := mul_nonneg (sub_pos.mpr hQ).le (physicalEdgeMass_nonneg m ρ u true)
  exact (abs_sub_le _ 0 _).trans (by
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg ha,abs_of_nonneg hb]
    exact add_le_add
      ((mul_le_of_le_one_left (physicalEdgeMass_nonneg m ρ u false) hQ.le).trans
        (physicalEdgeMass_le m ρ u false))
      ((mul_le_of_le_one_left (physicalEdgeMass_nonneg m ρ u true) (by linarith)).trans
        (physicalEdgeMass_le m ρ u true)) |>.trans (by rw [add_comm]))

theorem actualBulk_entropy_uniform (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    actualBulkEntropy m q ρ ≤ 2 + FA1F.theta (1-q) +
      max (-Real.log q) (-Real.log (1-q)) := by
  have hcut := actual_far_endpoint_cutoff m hq hQ ρ hρ (L:=1) le_rfl
  have he : Real.exp (-1:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  simp only [one_mul] at hcut
  have hend := actualEndpointImbalance_le_one m hq hQ ρ
  have hJ := shiftJ_nonneg m hq hQ ρ hρ
  have hC := shiftCross_nonneg m hq hQ ρ hρ
  have hR := mul_nonneg hq.le (actualR_entropy_nonneg m hq hQ ρ hρ)
  have hT := actualT_entropy_upper m hq hQ ρ hρ
  have hP := mul_le_mul_of_nonneg_left hT (sub_pos.mpr hQ).le
  have hθ : 0≤FA1F.theta (1-q) :=
    neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hQ).le (by linarith))
  have hd : (∫ x,frontDrift q x ∂ρ) ≤ 1 := by
    have HI : Integrable (frontDrift q) ρ := by
      apply integrable_prefix (m:=1) _ ρ
      intro x y h
      unfold frontDrift
      rw [h 0 (by decide : 0<1)]
    simpa using integral_mono HI (integrable_const (1:ℝ)) (fun x => by
      unfold frontDrift
      split <;> linarith)
  have hd' := mul_le_mul_of_nonneg_left hd hθ
  rw [mul_one] at hd'
  have H := actual_front_entropy_balance m hq hQ ρ hρ
  have hM : 0≤max (-Real.log q) (-Real.log (1-q)) :=
    le_trans (neg_nonneg.mpr (Real.log_nonpos hq.le hQ.le)) (le_max_left _ _)
  have hT' := hP.trans (mul_le_of_le_one_left hM (by linarith))
  linarith only [H,hcut,he,hend,hJ,hC,hR,hd',hT']

#print axioms actualBulk_entropy_uniform
end FA1FFront
