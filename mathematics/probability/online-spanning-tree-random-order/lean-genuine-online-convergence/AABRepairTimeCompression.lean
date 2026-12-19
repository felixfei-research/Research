import AABValue
open MeasureTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1300000
variable {K : ℕ}

theorem dynamics_control_smul (z : State K) (u : Rates K) (c : ℝ) :
    dynamics z (c • u) = c • dynamics z u := by
  funext k
  unfold dynamics drift qOf gOf
  simp only [Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring

theorem running_control_smul (z : State K) (u : Rates K) (c : ℝ) :
    running z (c • u) = c^2 * running z u := by
  unfold running qOf gOf
  simp only [Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring

def compressControl (c : ℝ) (u : ℝ → Rates K) : ℝ → Rates K := fun t => c • u (c*t)
def compressState (c : ℝ) (z : ℝ → State K) : ℝ → State K := fun t => z (c*t)

theorem compressControl_valid {c M : ℝ} (hc : 0 ≤ c) {u : ℝ → Rates K} (hu : isControl M u) :
    isControl (c*M) (compressControl c u) := by
  refine ⟨measurable_const.smul (hu.1.comp (measurable_const.mul measurable_id)),?_⟩
  intro t
  constructor
  · intro i
    exact mul_nonneg hc ((hu.2 (c*t)).1 i)
  · intro i
    exact mul_le_mul_of_nonneg_left ((hu.2 (c*t)).2 i) hc

theorem compressSolution {c h₀ h : ℝ} (hc : 0<c) (hch : c*h₀ = h)
    {u : ℝ → Rates K} {z : ℝ → State K} (hz : Solution h u z) :
    Solution h₀ (compressControl c u) (compressState c z) := by
  refine ⟨hz.continuous_path.comp (continuous_const.mul continuous_id),?_,?_,?_⟩
  · intro t ht
    exact hz.feasible_path (c*t) ⟨mul_nonneg hc.le ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq hch⟩
  · simpa [compressState] using hz.initial_eq
  · intro a b ha hab hb
    have haa : 0 ≤ c*a := mul_nonneg hc.le ha
    have habb : c*a ≤ c*b := mul_le_mul_of_nonneg_left hab hc.le
    have hbb : c*b ≤ h := (mul_le_mul_of_nonneg_left hb hc.le).trans_eq hch
    rw [show compressState c z b = z (c*b) from rfl,
      show compressState c z a = z (c*a) from rfl,hz.drift_integral _ _ haa habb hbb]
    simp only [compressState,compressControl,dynamics_control_smul,
      intervalIntegral.integral_smul]
    exact (intervalIntegral.smul_integral_comp_mul_left (fun t => dynamics (z t) (u t)) c).symm

theorem compressCost {c h₀ h A : ℝ} (hc : 0<c) (hc1 : 1≤c) (hch : c*h₀ = h)
    (hA : 0≤A) {u : ℝ → Rates K} {z : ℝ → State K} (hh : 0≤h)
    (hz : Solution h u z) :
    actualCost h₀ A (compressControl c u) (compressState c z) ≤ c*actualCost h A u z := by
  have hterm : 0 ≤ terminal A (z h) :=
    mul_nonneg hA (sum_nonneg fun i _ => (hz.feasible_path h ⟨hh,le_rfl⟩).1 i)
  have hI : (∫ t in 0..h₀, running (compressState c z t) (compressControl c u t)) =
      c * ∫ t in 0..h, running (z t) (u t) := by
    simp only [compressState,compressControl,running_control_smul,intervalIntegral.integral_const_mul]
    let f (t : ℝ) := running (z t) (u t)
    change c^2 * (∫ x in 0..h₀, f (c*x)) = c * (∫ x in 0..h, f x)
    rw [intervalIntegral.integral_comp_mul_left f hc.ne',mul_zero,hch,smul_eq_mul]
    field_simp [hc.ne']
  unfold actualCost
  rw [hI,show compressState c z h₀ = z h by simp [compressState,hch], mul_add]
  exact add_le_add_left (le_mul_of_one_le_left hterm hc1) _

theorem actualControl_time_compression {h₀ h M A : ℝ} (hh₀ : 0<h₀) (hh : h₀ ≤ h)
    (hM : 0≤M) (hA : 0≤A) (K : ℕ) :
    continuousValue K h₀ ((h/h₀)*M) A ≤ (h/h₀)*continuousValue K h M A := by
  let c := h/h₀
  have hc : 0<c := div_pos (hh₀.trans_le hh) hh₀
  have hc1 : 1≤c := (le_div_iff₀ hh₀).mpr (by simpa using hh)
  have hch : c*h₀ = h := div_mul_cancel₀ _ hh₀.ne'
  let L := continuousValue K h₀ (c*M) A
  have hBD := (continuousCosts_valid K hh₀.le (mul_nonneg hc.le hM) hA).2
  have hNE := (continuousCosts_valid K (hh₀.le.trans hh) hM hA).1
  have hs : L/c ≤ continuousValue K h M A := by
    apply le_csInf hNE
    rintro _ ⟨u,z,hu,hz,rfl⟩
    apply (div_le_iff₀ hc).mpr
    rw [mul_comm (actualCost h A u z) c]
    apply (csInf_le hBD ⟨_,_,compressControl_valid hc.le hu,compressSolution hc hch hz,rfl⟩).trans
    exact compressCost hc hc1 hch hA (hh₀.le.trans hh) hz
  change L ≤ c * continuousValue K h M A
  simpa only [mul_comm] using (div_le_iff₀ hc).mp hs

#print axioms actualControl_time_compression
