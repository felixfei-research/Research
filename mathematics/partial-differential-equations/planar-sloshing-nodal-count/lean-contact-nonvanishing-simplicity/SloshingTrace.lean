import SloshingBootstrap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
namespace SloshingContact

def PowerNear (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ C ≥ 0, ∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ C * t ^ γ

theorem power_near_integrable (f : ℝ → ℝ) (hf : Measurable f)
    {β r : ℝ} (hr : 0 < r) (hβ : -1 < β*r)
    (hp : PowerNear f β) :
    IntegrableOn (fun t => |f t| ^ r) (Ioo (0:ℝ) 1) := by
  obtain ⟨C,hC,hp⟩ := hp
  have hI : IntegrableOn (fun t : ℝ => t ^ (β*r)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).2 hβ
  have hm : Measurable (fun t => |f t| ^ r) := by simpa [Real.norm_eq_abs] using hf.norm.pow_const (r : ℝ)
  have hi := hI.const_mul (C^r)
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (C * t ^ β) ^ r := Real.rpow_le_rpow (abs_nonneg _) (hp t ht) hr.le
    _ = _ := by rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul ht0.le]

theorem power_far_integrable (f : ℝ → ℝ) (hf : Measurable f)
    {r : ℝ} (hr : 1 ≤ r) (h2 : r ≤ 2)
    (hL1 : IntegrableOn (fun t => |f t|) (Ici (1:ℝ)))
    (hL2 : IntegrableOn (fun t => |f t| ^ (2:ℕ)) (Ici (1:ℝ))) :
    IntegrableOn (fun t => |f t| ^ r) (Ici (1:ℝ)) := by
  have hm : Measurable (fun t => |f t| ^ r) := by simpa [Real.norm_eq_abs] using hf.norm.pow_const (r : ℝ)
  apply Integrable.mono' (hL1.add hL2) hm.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hz : f t = 0
  · simp [hz, Real.zero_rpow (by linarith : r ≠ 0)]
  by_cases hh : |f t| ≤ 1
  · calc
      _ ≤ |f t| ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) hh hr
      _ ≤ _ := by rw [Real.rpow_one]; exact le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ |f t| ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hh) h2
      _ ≤ _ := by rw [Real.rpow_ofNat]; exact le_add_of_nonneg_left (abs_nonneg _)

theorem power_near_mul (u v : ℝ → ℝ) {β γ : ℝ} (hu : PowerNear u β)
    (hv : PowerNear v γ) : PowerNear (fun t => u t * v t) (β+γ) := by
  obtain ⟨C,hC,hu⟩ := hu
  obtain ⟨D,hD,hv⟩ := hv
  refine ⟨C*D, mul_nonneg hC hD, fun t ht => ?_⟩
  have ht0 := ht.1
  rw [abs_mul, Real.rpow_add ht0]
  calc
    _ ≤ (C * t^β) * (D * t^γ) := mul_le_mul (hu t ht) (hv t ht) (abs_nonneg _)
      (by positivity)
    _ = _ := by ring

theorem bootstrap_actual_trace (weight a g : ℝ → ℝ) (hg : Measurable g)
    {θ γ₀ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ₀) (hh : γ₀ ≤ 1/2)
    (hw : PowerNear weight (θ-1))
    (hgEq : ∀ t > 0, g t = weight t * a t)
    (hL1 : IntegrableOn (fun t => |g t|) (Ici (1:ℝ)))
    (hL2 : IntegrableOn (fun t => |g t| ^ (2:ℕ)) (Ici (1:ℝ)))
    (hStart : PowerNear a γ₀)
    -- Generic Hilbert boundedness + Sobolev estimate for the trace vanishing at zero.
    (hSobolev : ∀ r : ℝ, 1 < r → r ≤ 2 →
      IntegrableOn (fun t => |g t| ^ r) (Ioi (0:ℝ)) → PowerNear a (1-1/r)) :
    PowerNear a (1/2) ∧ IntegrableOn (fun t => |g t| ^ (2:ℕ)) (Ioi (0:ℝ)) := by
  let s := fun n : ℕ => Nat.rec (motive := fun _ => ℝ) γ₀ (fun _ x => gainExponent θ x) n
  have hunion : Ioi (0:ℝ) = Ioo 0 1 ∪ Ici 1 := by
    apply Set.ext
    intro t
    change (0<t) ↔ (0<t ∧ t<1) ∨ 1≤t
    constructor
    · intro ht
      rcases lt_or_ge t (1:ℝ) with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · rintro (h|h)
      · exact h.1
      · linarith
  have step {γ : ℝ} (hp : 0 < γ) (hle : γ ≤ 1/2) (hy : PowerNear a γ) :
      IntegrableOn (fun t => |g t| ^ (1-gainExponent θ γ)⁻¹) (Ioi (0:ℝ)) := by
    obtain ⟨_,_,_,hr,hr2,_,hexp⟩ := bootstrap_exponents θ γ hθ hp hle
    have hpp : PowerNear g (θ+γ-1) := by
      obtain ⟨K,hK,hKp⟩ := power_near_mul weight a hw hy
      refine ⟨K,hK,fun t ht => ?_⟩
      rw [hgEq t ht.1]
      convert hKp t ht using 3 <;> ring
    rw [hunion, integrableOn_union]
    exact ⟨power_near_integrable g hg (by linarith) hexp hpp,
      power_far_integrable g hg hr.le hr2 hL1 hL2⟩
  have hstep (n : ℕ) : 0 < s n ∧ s n ≤ 1/2 ∧ PowerNear a (s n) := by
    induction n with
    | zero => exact ⟨hγ,hh,hStart⟩
    | succ n ih =>
      obtain ⟨hp,hle,hy⟩ := ih
      obtain ⟨hp',hle',_,hr,hr2,heq,_⟩ := bootstrap_exponents θ (s n) hθ hp hle
      refine ⟨hp',hle',?_⟩
      change PowerNear a (gainExponent θ (s n))
      rw [← heq]
      exact hSobolev _ hr hr2 (step hp hle hy)
  obtain ⟨N,hN⟩ := finite_bootstrap_schedule θ γ₀ hθ hγ hh
  have hN' : s N = 1/2 := hN N le_rfl
  obtain ⟨_,_,ha⟩ := hstep N
  rw [hN'] at ha
  refine ⟨ha,?_⟩
  have hLast := step (γ := 1/2) (by norm_num) le_rfl ha
  have he : gainExponent θ (1/2) = 1/2 := min_eq_left (by linarith)
  rw [he] at hLast
  norm_num [Real.rpow_ofNat] at hLast ⊢
  exact hLast

end SloshingContact
