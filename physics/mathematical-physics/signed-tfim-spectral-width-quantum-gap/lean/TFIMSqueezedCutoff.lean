import TFIMSqueezedTrial
import Mathlib.Analysis.SpecificLimits.Normed
namespace SignedTFIM
open Filter
open scoped Topology

theorem squeezedBoundary_tendsto_zero
    (η w : ℝ) (hη : 0 < η) (hw : 0 < w) (hwη : w < η) (p : Bool) :
    let r := squeezingRatio η w
    let u := squeezedTrial r p
    Tendsto (fun k : ℕ => fockParityOff w p k * u (k+1) * u k) atTop (𝓝 0) := by
  let r := squeezingRatio η w
  let u := squeezedTrial r p
  obtain ⟨hr,hr1,_,_⟩ := squeezingRatio_identities η w hη hw hwη
  change 0 < r at hr
  change r < 1 at hr1
  have hr2 : r^2 < 1 := by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hz (j : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one j (sq_nonneg r) hr2
  have h0 : Tendsto (fun k : ℕ => (r^2)^k) atTop (𝓝 0) := by simpa using hz 0
  have h1 : Tendsto (fun k : ℕ => (k:ℝ)*(r^2)^k) atTop (𝓝 0) := by simpa using hz 1
  have h2 : Tendsto (fun k : ℕ => (k:ℝ)^2*(r^2)^k) atTop (𝓝 0) := hz 2
  have hB : Tendsto (fun k : ℕ => w/2*r*(2*(k:ℝ)+3)*(2*(k:ℝ)+1)*(r^2)^k)
      atTop (𝓝 0) := by
    convert (((h2.const_mul 4).add (h1.const_mul 8)).add (h0.const_mul 3)).const_mul (w/2*r)
      using 1
    · funext k
      ring
    · ring_nf
  change Tendsto (fun k : ℕ => fockParityOff w p k*u (k+1)*u k) atTop (𝓝 0)
  apply squeeze_zero_norm' (eventually_atTop.mpr ⟨0,?_⟩) hB
  intro k _
  have hp : 0 ≤ parityOffset p ∧ parityOffset p ≤ 1 := by cases p <;> norm_num [parityOffset]
  have hp0 := hp.1
  have hbase : 0 ≤ w/2*r := by positivity
  have hCoef : 0 ≤ w/2*r*(2*(k:ℝ)+1+2*parityOffset p) := by positivity
  have hCoefLe : w/2*r*(2*(k:ℝ)+1+2*parityOffset p) ≤ w/2*r*(2*(k:ℝ)+3) := by
    exact mul_le_mul_of_nonneg_left (by linarith [hp.2]) hbase
  have hf := fockParityOff_forward w r p k
  change fockParityOff w p k*u (k+1) = _ at hf
  rw [hf,show -(w/2)*r*(2*(k:ℝ)+1+2*parityOffset p)*squeezedTrial r p k*u k =
    -(w/2*r*(2*(k:ℝ)+1+2*parityOffset p)*(u k)^2) by change _ = _; unfold u; ring,
    Real.norm_eq_abs,abs_neg,abs_of_nonneg (mul_nonneg hCoef (sq_nonneg _))]
  rw [mul_assoc (w / 2 * r * (2 * (k:ℝ) + 3))]
  exact mul_le_mul hCoefLe (squeezedTrial_sq_growth r p k) (sq_nonneg _) (by positivity)
#print axioms squeezedBoundary_tendsto_zero

noncomputable def truncatedParityNormSq (u : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), (u k)^2

theorem truncatedParityNormSq_pos (r : ℝ) (p : Bool) (K : ℕ) :
    1 ≤ truncatedParityNormSq (squeezedTrial r p) K := by
  unfold truncatedParityNormSq
  have hh : (squeezedTrial r p 0)^2 ≤ ∑ k ∈ Finset.range (K+1), (squeezedTrial r p k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (squeezedTrial r p k)) (Finset.mem_range.mpr (by omega))
  simpa [squeezedTrial] using hh

theorem truncatedParityRayleigh_tendsto
    (η w : ℝ) (hη : 0 < η) (hw : 0 < w) (hwη : w < η) (p : Bool) :
    let u := squeezedTrial (squeezingRatio η w) p
    Tendsto (fun K => truncatedParityEnergy η w p u K / truncatedParityNormSq u K) atTop
      (𝓝 ((2*parityOffset p+1)*Real.sqrt (η*(η-w))-η)) := by
  let r := squeezingRatio η w
  let u := squeezedTrial r p
  let e := (2*parityOffset p+1)*Real.sqrt (η*(η-w))-η
  let b := fun k => fockParityOff w p k * u (k+1) * u k
  have hb : Tendsto b atTop (𝓝 0) := squeezedBoundary_tendsto_zero η w hη hw hwη p
  have hn (K) : 1 ≤ truncatedParityNormSq u K := truncatedParityNormSq_pos r p K
  have hz : Tendsto (fun K => b K / truncatedParityNormSq u K) atTop (𝓝 0) := by
    have hb' : Tendsto (fun k => ‖b k‖) atTop (𝓝 0) := by simpa only [norm_zero] using hb.norm
    apply squeeze_zero_norm' (eventually_atTop.mpr ⟨0,?_⟩) hb'
    intro k _
    have hp : 0 < truncatedParityNormSq u k := lt_of_lt_of_le zero_lt_one (hn k)
    rw [norm_div, Real.norm_of_nonneg hp.le]
    apply (div_le_iff₀ hp).mpr
    calc
      ‖b k‖ = ‖b k‖ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hn k) (norm_nonneg (b k))
  have he (K) : truncatedParityEnergy η w p u K / truncatedParityNormSq u K =
      e-b K/truncatedParityNormSq u K := by
    have hp : truncatedParityNormSq u K ≠ 0 := (lt_of_lt_of_le zero_lt_one (hn K)).ne'
    rw [show truncatedParityEnergy η w p u K = e*truncatedParityNormSq u K-b K from
      truncatedParityEnergy_exact η w hη hw hwη p K,sub_div,mul_div_cancel_right₀ _ hp]
  change Tendsto (fun K => truncatedParityEnergy η w p u K / truncatedParityNormSq u K) atTop (𝓝 e)
  simp_rw [he]
  simpa only [sub_zero] using tendsto_const_nhds.sub hz

#print axioms truncatedParityRayleigh_tendsto
end SignedTFIM
