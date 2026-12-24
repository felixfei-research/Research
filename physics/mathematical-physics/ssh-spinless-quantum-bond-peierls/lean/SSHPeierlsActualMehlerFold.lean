import SSHPeierlsReplicaFold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.ZMod.Basic

noncomputable section
open scoped BigOperators

namespace SSHPeierls

/-- The actual independent bond circles: the bond label is fixed and time advances modulo n. -/
def bondTimeStep (β : Type*) (n : ℕ) : β × ZMod n ≃ β × ZMod n where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by rcases p with ⟨b, j⟩; simp
  right_inv p := by rcases p with ⟨b, j⟩; simp

@[simp] theorem bondTimeStep_apply {β : Type*} (n : ℕ) (b : β) (j : ZMod n) :
    bondTimeStep β n (b,j) = (b,j+1) := rfl

def mehlerA (M ω h : ℝ) : ℝ :=
  (M * ω / 2) * (Real.cosh (ω*h) / Real.sinh (ω*h))

def mehlerD (M ω h : ℝ) : ℝ :=
  M * ω / Real.sinh (ω*h)

private theorem hyperbolic_half_ratio {z : ℝ} (hz : 0 < z) :
    (Real.cosh z - 1) / Real.sinh z = Real.tanh (z / 2) := by
  let q : ℝ := z / 2
  have hq : 0 < q := div_pos hz (by norm_num)
  have hZ : z = 2*q := by dsimp only [q]; ring
  have hN : Real.cosh z - 1 = 2 * Real.sinh q ^ 2 := by
    rw [hZ, Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hD : Real.sinh z = 2 * Real.sinh q * Real.cosh q := by
    rw [hZ, Real.sinh_two_mul]
  rw [hN, hD, Real.tanh_eq_sinh_div_cosh]
  change (2 * Real.sinh q ^ 2) / (2 * Real.sinh q * Real.cosh q) =
    Real.sinh q / Real.cosh q
  field_simp [(Real.sinh_pos_iff.mpr hq).ne', (Real.cosh_pos q).ne'] <;> ring

theorem mehlerField_rate (M ω h : ℝ) (hx : 0 < ω*h) :
    4 * mehlerA M ω h - 2 * mehlerD M ω h = 2 * M * ω * Real.tanh (ω*h/2) := by
  calc
    4 * mehlerA M ω h - 2 * mehlerD M ω h =
        (2 * M * ω) * ((Real.cosh (ω*h) - 1) / Real.sinh (ω*h)) := by
      unfold mehlerA mehlerD
      ring
    _ = _ := by rw [hyperbolic_half_ratio hx]

section Mesh
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def meshPower (step : ι ≃ ι) : Sum ι ι → ι → ℕ
  | .inl j => sitePower j + sitePower (step j)
  | .inr j => sitePower j

def meshCoupling (step : ι ≃ ι) (A D t : ℝ) (r : ι → ℝ) : Sum ι ι → ℝ
  | .inl j => D * r j * r (step j)
  | .inr j => (4*A - 2*D) * t * r j

def linkConstant (A D t a b : ℝ) : ℝ := -A*(a^2 + b^2 + 2*t^2) + D*t^2

def meshConstant (step : ι ≃ ι) (A D t : ℝ) (r : ι → ℝ) : ℝ :=
  ∑ j, linkConstant A D t (r j) (r (step j))

/-- The literal shifted Mehler exponent before the signs have been summed. -/
def meshMehlerExponent (step : ι ≃ ι) (A D t : ℝ) (r : ι → ℝ) (s : ι → Bool) : ℝ :=
  ∑ j, (-A*((sign (s j)*r j - t)^2 + (sign (s (step j))*r (step j) - t)^2) +
    D*(sign (s j)*r j - t)*(sign (s (step j))*r (step j) - t))

private def halfField (A D t r : ℝ) (s : Bool) : ℝ := (2*A-D)*t*r*sign s

private theorem shifted_link (A D t a b : ℝ) (s u : Bool) :
    -A*((sign s*a-t)^2+(sign u*b-t)^2)+D*(sign s*a-t)*(sign u*b-t) =
      linkConstant A D t a b + D*a*b*(sign s*sign u) + halfField A D t a s +
        halfField A D t b u := by
  cases s <;> cases u <;> simp only [sign, linkConstant, halfField] <;> ring

/-- All seam and endpoint factors are accounted for: each site field is counted twice. -/
theorem meshMehlerExponent_eq (step : ι ≃ ι) (A D t : ℝ) (r : ι → ℝ) (s : ι → Bool) :
    meshMehlerExponent step A D t r s = meshConstant step A D t r +
      action Finset.univ (meshPower step) (meshCoupling step A D t r) s := by
  have H : meshMehlerExponent step A D t r s =
      ∑ j, (linkConstant A D t (r j) (r (step j)) +
        D*r j*r (step j)*(sign (s j)*sign (s (step j))) + halfField A D t (r j) (s j) +
        halfField A D t (r (step j)) (s (step j))) := by
    unfold meshMehlerExponent
    exact Finset.sum_congr rfl (fun j _ => shifted_link A D t (r j) (r (step j)) (s j) (s (step j)))
  rw [H]
  simp only [Finset.sum_add_distrib]
  have hre : (∑ j, halfField A D t (r (step j)) (s (step j))) =
      ∑ j, halfField A D t (r j) (s j) := step.sum_comp (fun j => halfField A D t (r j) (s j))
  rw [hre]
  unfold meshConstant action
  rw [Fintype.sum_sum_type]
  simp only [meshPower, meshCoupling, monomial_add, monomial_sitePower]
  have hfield (j : ι) :
      (4*A-2*D)*t*r j*sign (s j) = halfField A D t (r j) (s j) + halfField A D t (r j) (s j) := by
    unfold halfField
    ring
  simp only [hfield, Finset.sum_add_distrib]
  ring

/-- The actual (J_l) and (h_l) from the positive-frequency harmonic loop are ferromagnetic. -/
theorem physical_meshCoupling_nonneg (step : ι ≃ ι) (M ω h t : ℝ)
    (hM : 0 < M) (hω : 0 < ω) (hh : 0 < h) (ht : 0 ≤ t) (r : ι → ℝ)
    (hr : ∀ j, 0 ≤ r j) (i : Sum ι ι) :
    0 ≤ meshCoupling step (mehlerA M ω h) (mehlerD M ω h) t r i := by
  have hx : 0 < ω*h := mul_pos hω hh
  have hD : 0 ≤ mehlerD M ω h :=
    (div_pos (mul_pos hM hω) (Real.sinh_pos_iff.mpr hx)).le
  cases i with
  | inl j => exact mul_nonneg (mul_nonneg hD (hr j)) (hr (step j))
  | inr j =>
      change 0 ≤ (4 * mehlerA M ω h - 2 * mehlerD M ω h) * t * r j
      rw [mehlerField_rate M ω h hx, Real.tanh_eq_sinh_div_cosh]
      exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) hω.le)
          (div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hx.le (by norm_num)))
            (Real.cosh_pos _).le)) ht) (hr j)

/-- The actual fixed-radius sum with the Mehler weight, before any limiting mesh or Trotter argument. -/
def physicalFold (step : ι ≃ ι) (M ω h t : ℝ) (r : ι → ℝ)
    (F : Finset κ) (c : κ → ℝ) (word : κ → ι → ℕ) (u : ι → ℕ) : ℝ :=
  ∑ s : ι → Bool, (monomial u s * Real.exp (meshMehlerExponent step
    (mehlerA M ω h) (mehlerD M ω h) t r s)) * signPolynomial F c word s

theorem physicalFold_eq (step : ι ≃ ι) (M ω h t : ℝ) (r : ι → ℝ)
    (F : Finset κ) (c : κ → ℝ) (word : κ → ι → ℕ) (u : ι → ℕ) :
    physicalFold step M ω h t r F c word u =
      Real.exp (meshConstant step (mehlerA M ω h) (mehlerD M ω h) t r) *
        foldedMoment Finset.univ (meshPower step)
          (meshCoupling step (mehlerA M ω h) (mehlerD M ω h) t r) F c word u := by
  unfold physicalFold foldedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [meshMehlerExponent_eq, Real.exp_add]
  ring

/-- Strict positivity at every fixed radius mesh, under the physical sign law and a
finite electronic expansion with a positive constant term. -/
theorem physicalFold_partition_pos (step : ι ≃ ι) (M ω h t : ℝ)
    (hM : 0 < M) (hω : 0 < ω) (hh : 0 < h) (ht : 0 ≤ t) (r : ι → ℝ)
    (hr : ∀ j, 0 ≤ r j) (F : Finset κ) (c : κ → ℝ) (hc : ∀ j ∈ F, 0 ≤ c j)
    (word : κ → ι → ℕ) (j₀ : κ) (hj₀ : j₀ ∈ F) (hc₀ : 0 < c j₀) (hw₀ : word j₀ = 0) :
    0 < physicalFold step M ω h t r F c word 0 := by
  rw [physicalFold_eq]
  exact mul_pos (Real.exp_pos _) (foldedPartition_pos Finset.univ (meshPower step) _
    (fun i _ => physical_meshCoupling_nonneg step M ω h t hM hω hh ht r hr i)
    F c hc word j₀ hj₀ hc₀ hw₀)

theorem physicalFold_endpoint_insertion_raw (step : ι ≃ ι) (M ω h t : ℝ)
    (hM : 0 < M) (hω : 0 < ω) (hh : 0 < h) (ht : 0 ≤ t) (r : ι → ℝ)
    (hr : ∀ j, 0 ≤ r j) (F : Finset κ) (c : κ → ℝ) (hc : ∀ j ∈ F, 0 ≤ c j)
    (word : κ → ι → ℕ) (j : ι) :
    moment Finset.univ (meshPower step) (meshCoupling step (mehlerA M ω h) (mehlerD M ω h) t r)
        (sitePower j) * physicalFold step M ω h t r F c word 0 ≤
      physicalFold step M ω h t r F c word (sitePower j) *
        moment Finset.univ (meshPower step) (meshCoupling step (mehlerA M ω h) (mehlerD M ω h) t r)
          0 := by
  let K := meshCoupling step (mehlerA M ω h) (mehlerD M ω h) t r
  let C := Real.exp (meshConstant step (mehlerA M ω h) (mehlerD M ω h) t r)
  simp only [physicalFold_eq]
  change moment Finset.univ (meshPower step) K (sitePower j) *
      (C * foldedMoment Finset.univ (meshPower step) K F c word 0) ≤
    (C * foldedMoment Finset.univ (meshPower step) K F c word (sitePower j)) *
      moment Finset.univ (meshPower step) K 0
  have hcore := foldedInsertion_raw Finset.univ (meshPower step) K
    (fun a _ => physical_meshCoupling_nonneg step M ω h t hM hω hh ht r hr a)
    F c hc word (sitePower j)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  calc
    _ = C * (moment Finset.univ (meshPower step) K (sitePower j) *
        foldedMoment Finset.univ (meshPower step) K F c word 0) := by ring
    _ ≤ C * (foldedMoment Finset.univ (meshPower step) K F c word (sitePower j) *
        moment Finset.univ (meshPower step) K 0) := mul_le_mul_of_nonneg_left hcore hC
    _ = _ := by ring

end Mesh
end SSHPeierls
