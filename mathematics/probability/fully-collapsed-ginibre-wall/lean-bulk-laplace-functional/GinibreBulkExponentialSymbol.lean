import GinibreBulkExponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter Finset Set
open scoped ENNReal Topology Real ComplexConjugate

namespace GinibreWall
noncomputable section

lemma bulkFourier_pow_mul_ae (T : BulkEnd) (a : ℝ → ℂ)
    (h : ∀ x : BulkL2, bulkFourierL2Unitary (T x) =ᵐ[volume] fun p => a p * bulkFourierL2Unitary x p)
    (j : ℕ) (f : BulkL2) :
    bulkFourierL2Unitary ((T^j) f) =ᵐ[volume] fun p => a p^j * bulkFourierL2Unitary f p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    filter_upwards [h ((T^j) f), ih] with p hp hq
    rw [hp,hq,pow_succ']
    ring

theorem bulkFourier_exp_mul_ae (T : BulkEnd) (a : ℝ → ℂ)
    (h : ∀ x : BulkL2, bulkFourierL2Unitary (T x) =ᵐ[volume] fun p => a p * bulkFourierL2Unitary x p)
    (f : BulkL2) :
    bulkFourierL2Unitary (NormedSpace.exp ℂ T f) =ᵐ[volume]
      fun p => Complex.exp (a p) * bulkFourierL2Unitary f p := by
  let F := bulkFourierL2Unitary
  let z := fun j : ℕ => ((j.factorial : ℂ)⁻¹) • (T^j) f
  let S := fun n : ℕ => F (∑ j ∈ range n, z j)
  have ht : Tendsto S atTop (𝓝 (F (NormedSpace.exp ℂ T f))) := by
    have hh := ((ContinuousLinearMap.apply ℂ BulkL2 f).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)).tendsto_sum_nat
    exact (F.continuous.tendsto _).comp hh
  obtain ⟨sub, hsub, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hz : ∀ n : ℕ, S n =ᵐ[volume] fun p =>
      (∑ j ∈ range n, a p^j/(j.factorial : ℂ)) * F f p := by
    intro n
    induction n with
    | zero => simpa [S] using Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
    | succ n ih =>
      have h' : F (z n) =ᵐ[volume] fun p =>
          (a p^n / (n.factorial : ℂ)) * F f p := by
        unfold z
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul ((n.factorial : ℂ)⁻¹) (F ((T^n) f)),
          bulkFourier_pow_mul_ae T a h n f] with p hp hq
        rw [hp,Pi.smul_apply,smul_eq_mul]
        change F ((T^n) f) p = _ at hq
        rw [hq,div_eq_mul_inv]
        ring
      have hn : S (n+1) = S n + F (z n) := by simp [S,sum_range_succ,map_add]
      filter_upwards [ih,h',Lp.coeFn_add (S n) (F (z n))] with p hp hq hR
      rw [hn,hR,Pi.add_apply,hp,hq,sum_range_succ,add_mul]
  have hall : ∀ᵐ p ∂(volume : Measure ℝ), ∀ n : ℕ,
      S n p = (∑ j ∈ range n, a p^j/(j.factorial : ℂ)) * F f p := ae_all_iff.2 hz
  filter_upwards [hAE,hall] with p h₁ h₂
  have hh := (NormedSpace.expSeries_div_hasSum_exp ℂ (a p)).tendsto_sum_nat
  have hh' : Tendsto (fun n => S n p) atTop (𝓝 (Complex.exp (a p) * F f p)) := by
    simpa only [Complex.exp_eq_exp_ℂ,h₂] using hh.mul (tendsto_const_nhds (x := F f p))
  exact tendsto_nhds_unique h₁ (hh'.comp hsub.tendsto_atTop)

def bulkLimitTT (y₀ e : ℝ) (he : 0 < e) (u : ℝ) : BulkEnd :=
  bulkLimitTranslationStar y₀ e he u * bulkLimitTranslation y₀ e he u

theorem bulkLimitTT_band_ae (y₀ e : ℝ) (he : 0 < e) (u : ℝ) (f : BulkL2) :
    bulkFourierL2Unitary (bulkLimitTT y₀ e he u f) =ᵐ[volume]
      fun p => if bulkEnergy y₀ p < e then
        Complex.exp (2*(u:ℂ)*((2*π*p:ℝ):ℂ)) * bulkFourierL2Unitary f p
      else bulkFourierL2Unitary f p := by
  let F := bulkFourierL2Unitary
  let a := fun p : ℝ => if bulkEnergy y₀ p < e then (-(u:ℂ)*Complex.I)*bulkShiftPhase y₀ p 1 else 0
  let b := fun p : ℝ => if bulkEnergy y₀ p < e then ((u:ℂ)*Complex.I)*bulkShiftPhase y₀ p (-1) else 0
  have ha (x : BulkL2) : F (((-(u:ℂ)*Complex.I) • bulkLimitShift y₀ e 1 he (by norm_num)) x) =ᵐ[volume]
      fun p => a p * F x p := by
    simp only [ContinuousLinearMap.smul_apply,map_smul]
    filter_upwards [bulkLimitShift_ae y₀ e 1 he (by norm_num) x,
      Lp.coeFn_smul (-(u:ℂ)*Complex.I) (F (bulkLimitShift y₀ e 1 he (by norm_num) x))] with p hp hq
    rw [hq,Pi.smul_apply,smul_eq_mul]
    change F _ p = _ at hp
    rw [hp]
    unfold a
    split <;> simp [mul_assoc,F]
  have hb (x : BulkL2) : F ((((u:ℂ)*Complex.I) • bulkLimitShift y₀ e (-1) he (by norm_num)) x) =ᵐ[volume]
      fun p => b p * F x p := by
    simp only [ContinuousLinearMap.smul_apply,map_smul]
    filter_upwards [bulkLimitShift_ae y₀ e (-1) he (by norm_num) x,
      Lp.coeFn_smul ((u:ℂ)*Complex.I) (F (bulkLimitShift y₀ e (-1) he (by norm_num) x))] with p hp hq
    rw [hq,Pi.smul_apply,smul_eq_mul]
    change F _ p = _ at hp
    rw [hp]
    unfold b
    split <;> simp [mul_assoc,F]
  unfold bulkLimitTT
  rw [ContinuousLinearMap.mul_apply]
  filter_upwards [bulkFourier_exp_mul_ae _ a ha f,
    bulkFourier_exp_mul_ae _ b hb (bulkLimitTranslation y₀ e he u f)] with p hp hq
  change bulkFourierL2Unitary (bulkLimitTranslation y₀ e he u f) p = _ at hp
  change bulkFourierL2Unitary (bulkLimitTranslationStar y₀ e he u (bulkLimitTranslation y₀ e he u f)) p = _ at hq
  rw [hq,hp,←mul_assoc,←Complex.exp_add]
  change _ = _
  unfold a b
  by_cases hp : bulkEnergy y₀ p < e
  · rw [if_pos hp,if_pos hp,if_pos hp]
    congr 2
    unfold bulkShiftPhase
    push_cast
    have hI := Complex.I_sq
    linear_combination -(4*(u:ℂ)*Real.pi*p) * hI
  · simp [hp]

#print axioms bulkLimitTT_band_ae

end
end GinibreWall
