import XuScaleKinetic
import Mathlib.Probability.Independence.Basic
open MeasureTheory Set
open scoped ENNReal
namespace XuLargeN

def CenteredConfinement {n : ℕ} (w : Fin n → ℝ → ℝ) (r T : ℝ) : Prop :=
  ∀ i t, t ∈ Icc (0:ℝ) T → |physicalPosition 1 0 0 (w i) t| < r

def OrderedSurvival {n : ℕ} (w : Fin n → ℝ → ℝ) (c : Fin n → ℝ) (T : ℝ) : Prop :=
  ∀ i j, i < j → ∀ t ∈ Icc (0:ℝ) T,
    physicalPosition 1 (c i) (3*c i/2) (w i) t < physicalPosition 1 (c j) (3*c j/2) (w j) t

noncomputable def centerForce {n : ℕ} (c : Fin n → ℝ) (i : Fin n) : ℝ := 3*c i/4

theorem centeredConfinement_symmetric {n : ℕ} (w : Fin n → ℝ → ℝ) (r T : ℝ) :
    CenteredConfinement (fun i t => -w i t) r T ↔ CenteredConfinement w r T := by
  have hn (i : Fin n) (t : ℝ) :
      physicalPosition 1 0 0 (fun t => -w i t) t =
        -physicalPosition 1 0 0 (w i) t := by
    have h := physicalPosition_scale 1 (-1) 0 0 t (by norm_num) (by norm_num) (w i)
    norm_num [div_neg] at h
    exact eq_neg_of_add_eq_zero_left (by linarith)
  simp only [CenteredConfinement, hn, abs_neg]

theorem shifted_confinement_forces_physical_order {n : ℕ} {c : Fin n → ℝ} {r T : ℝ}
    (hgap : ∀ i j, i < j → 2*r ≤ c j - c i)
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (h : CenteredConfinement (fun i t => w i t-centerForce c i*t) r T) :
    OrderedSurvival w c T := by
  intro i j hij t ht
  have he (l : Fin n) : physicalPosition 1 (c l) (3*c l/2) (w l) t =
      c l + physicalPosition 1 0 0 (fun s => w l s-centerForce c l*s) t := by
    have hc : Continuous (fun s => w l s-centerForce c l*s) := (hw l).sub (by fun_prop)
    have he := center_position_shift 1 (c l) t hc
    norm_num at he
    have hx : (fun s => w l s-centerForce c l*s+3*c l/4*s) = w l := by
      funext s
      unfold centerForce
      ring
    rwa [hx] at he
  rw [he i,he j]
  have hi := (abs_lt.mp (h i t ht)).2
  have hj := (abs_lt.mp (h j t ht)).1
  linarith [hgap i j hij]

theorem centered_blocks_imply_physical_confinement {Ω : Type*} (B : Ω → ℝ → ℝ)
    {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (n : ℕ) (w : ℝ → ℝ)
    (h : blockEvent B d (0,0) (fun s => w (d*s)/σ) (n+1) 0) :
    ∀ t ∈ Icc (0:ℝ) (d*n), |physicalPosition 1 0 0 w t| < d*σ := by
  intro t ht
  let s := t/d
  let k := ⌊s⌋₊
  have hs : 0 ≤ s := div_nonneg ht.1 hd.le
  have hsn : s ≤ n := (div_le_iff₀ hd).mpr (by simpa [mul_comm] using ht.2)
  have hk : (k:ℝ) ≤ s := Nat.floor_le hs
  have hk' : s < k+1 := Nat.lt_floor_add_one s
  have hkn : k < n+1 := by
    exact_mod_cast (show (k:ℝ) < n+1 by linarith)
  have hlocal : s-(k:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hpos := (h k hkn).1 (s-(k:ℝ)) hlocal
  have hk0 : (0:ℝ)+(k:ℝ)+(s-(k:ℝ)) = s := by ring
  dsimp only at hpos
  rw [hk0] at hpos
  have ht' : d*s = t := by dsimp [s]; field_simp
  have hscale := physicalPosition_scale d σ 0 0 s hd.ne' hσ.ne' w
  rw [mul_zero,mul_zero,ht'] at hscale
  rw [hscale,abs_mul,abs_of_nonneg (mul_nonneg hd.le hσ.le)]
  exact mul_lt_of_lt_one_right (mul_pos hd hσ) hpos


open ProbabilityTheory
open scoped BigOperators

noncomputable def shiftCost {n : ℕ} (k : Fin n → ℝ) (T : ℝ) : ℝ :=
  T * (∑ i, k i^2) / 2

/-- Generic finite-dimensional constant Cameron–Martin shift inequality
for symmetric Brownian path events. No kinetic dynamics in the input. -/
def symmetricVectorShiftBound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (W : Ω → Fin n → ℝ → ℝ) : Prop :=
  ∀ (T : ℝ) (k : Fin n → ℝ) (E : (Fin n → ℝ → ℝ) → Prop), 0 ≤ T →
    (∀ w, E (fun i t => -w i t) ↔ E w) →
    (∀ w v, (∀ i t, t ∈ Icc (0:ℝ) T → w i t = v i t) → (E w ↔ E v)) →
    MeasurableSet {ω | E (W ω)} →
    ENNReal.ofReal (Real.exp (-shiftCost k T))*μ {ω | E (W ω)} ≤
      μ {ω | E (fun i t => W ω i t-k i*t)}

theorem finite_particle_ordered_survival_lower {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (W : Ω → Fin n → ℝ → ℝ) (hW : ∀ ω i, Continuous (W ω i))
    (r T : ℝ) (hT : 0 ≤ T) (c : Fin n → ℝ)
    (hgap : ∀ i j, i < j → 2*r ≤ c j-c i)
    (hCM : symmetricVectorShiftBound μ W)
    (hLocal : ∀ w v : Fin n → ℝ → ℝ, (∀ i t, t ∈ Icc (0:ℝ) T → w i t = v i t) →
      (CenteredConfinement w r T ↔ CenteredConfinement v r T))
    (hMeas : MeasurableSet {ω | CenteredConfinement (W ω) r T})
    (hInd : iIndepSet (fun i => {ω | ∀ t ∈ Icc (0:ℝ) T,
      |physicalPosition 1 0 0 (W ω i) t| < r}) μ)
    (P : ℝ≥0∞)
    (hOne : ∀ i, P ≤ μ {ω | ∀ t ∈ Icc (0:ℝ) T,
      |physicalPosition 1 0 0 (W ω i) t| < r}) :
    ENNReal.ofReal (Real.exp (-shiftCost (centerForce c) T))*P^n ≤
      μ {ω | OrderedSurvival (W ω) c T} := by
  classical
  have hprod := hInd.meas_biInter Finset.univ
  have he : {ω | CenteredConfinement (W ω) r T} =
      ⋂ (i) (_ : i ∈ (Finset.univ : Finset (Fin n))),
      {ω | ∀ t ∈ Icc (0:ℝ) T, |physicalPosition 1 0 0 (W ω i) t| < r} := by
    ext ω
    simp [CenteredConfinement]
  have hm : P^n ≤ μ {ω | CenteredConfinement (W ω) r T} := by
    rw [he,hprod]
    simpa using (Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hOne i))
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-shiftCost (centerForce c) T)) *
        μ {ω | CenteredConfinement (W ω) r T} := mul_le_mul_left' hm _
    _ ≤ μ {ω | CenteredConfinement (fun i t => W ω i t-centerForce c i*t) r T} :=
      hCM T (centerForce c) (fun w => CenteredConfinement w r T) hT
        (fun w => centeredConfinement_symmetric w r T) hLocal hMeas
    _ ≤ _ := measure_mono (fun ω hω =>
      shifted_confinement_forces_physical_order hgap (W ω) (hW ω) hω)


theorem physicalVelocity_locality {δ b t : ℝ} (ht : 0 ≤ t) {w v : ℝ → ℝ}
    (he : ∀ s ∈ Icc (0:ℝ) t, w s = v s) :
    physicalVelocity δ b w t = physicalVelocity δ b v t := by
  unfold physicalVelocity tubeVelocityError
  rw [he t ⟨ht,le_rfl⟩]
  congr 3
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp
  rw [he s hs]

theorem physicalPosition_locality {δ a b t : ℝ} (ht : 0 ≤ t) {w v : ℝ → ℝ}
    (he : ∀ s ∈ Icc (0:ℝ) t, w s = v s) :
    physicalPosition δ a b w t = physicalPosition δ a b v t := by
  unfold physicalPosition
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp
  rw [physicalVelocity_locality hs.1 (fun u hu => he u ⟨hu.1, hu.2.trans hs.2⟩)]

theorem centeredConfinement_locality {n : ℕ} {r T : ℝ} (w v : Fin n → ℝ → ℝ)
    (he : ∀ i t, t ∈ Icc (0:ℝ) T → w i t = v i t) :
    CenteredConfinement w r T ↔ CenteredConfinement v r T := by
  have hx i t (ht : t ∈ Icc (0:ℝ) T) : physicalPosition 1 0 0 (w i) t =
      physicalPosition 1 0 0 (v i) t :=
    physicalPosition_locality ht.1 (fun u hu => he i u ⟨hu.1,hu.2.trans ht.2⟩)
  exact ⟨fun h i t ht => hx i t ht ▸ h i t ht, fun h i t ht => (hx i t ht).symm ▸ h i t ht⟩

end XuLargeN
