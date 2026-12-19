import QMCDoubleWellHeat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Set Filter
open scoped Topology
namespace QMC
noncomputable section

def heatScale (t : ℝ) : ℝ := t ^ (-(3/2:ℝ))

def gaussianFree3 {E : Type*} [MetricSpace E] (t : ℝ) (x y : E) : ℝ :=
  (2*Real.pi)^(-(3/2:ℝ))*heatScale t*Real.exp (-(dist x y)^2/(2*t))

def nuclearDoubleWell {E : Type*} [MetricSpace E] (left right x : E) : ℝ :=
  -(dist x left)⁻¹-(dist x right)⁻¹

theorem nuclear_double_well_nonpositive {E : Type*} [MetricSpace E] (left right x : E) :
    nuclearDoubleWell left right x ≤ 0 := by
  have (a : E) : 0 ≤ (dist x a)⁻¹ := inv_nonneg.mpr dist_nonneg
  unfold nuclearDoubleWell
  linarith [this left,this right]

theorem actual_double_well_heat_profiles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ e : E} (h12 : x₁≠x₂) (he : ‖e‖=1) (K : ℝ→E→E→ℝ) {C D : ℝ}
    (hC : 0<C) (hD : 0<D)
    (hGaussian : ∀ t : ℝ, 0<t → t≤1 → ∀ x y,
      gaussianFree3 t x y ≤ K t x y ∧
      K t x y ≤ C*heatScale t*Real.exp (-(dist x y)^2/(D*t))) :
    let a := (dist x₁ x₂ / 2)^2/D
    let L := (2*Real.pi)^(-(3/2:ℝ))*Real.exp (-1/2)
    let ray := fun s : ℝ=>x₂+s • e
    0<a ∧ 0<L ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, 0<heatScale (s^2) ∧ L*heatScale (s^2) ≤ K (s^2) x₂ (ray s) ∧
        K (s^2) x₁ (ray s) ≤ C*heatScale (s^2)*Real.exp (-a/(s^2)) := by
  dsimp
  have hx := dist_pos.mpr h12
  refine ⟨div_pos (sq_pos_of_pos (by linarith)) hD,by positivity,?_⟩
  have hSmall : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s<min (dist x₁ x₂/2) 1 :=
    (gt_mem_nhds (lt_min (by linarith) (by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hSmall, self_mem_nhdsWithin] with s hs hpos
  have hs0 : 0<s := hpos
  have hs1 : s<1 := lt_of_lt_of_le hs (min_le_right _ _)
  have hs2 : 0<s^2 := sq_pos_of_pos hs0
  have hs2' : s^2≤1 := by nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1.le)]
  have hM : 0 < heatScale (s^2) := Real.rpow_pos_of_pos hs2 _
  have hdist : dist x₂ (x₂+s • e) = s := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs0.le,he,mul_one]
  have hh := hGaussian (s^2) hs2 hs2'
  refine ⟨hM, ?_, ?_⟩
  · have heq : -(dist x₂ (x₂+s • e))^2/(2*s^2)=(-1/2:ℝ) := by
      rw [hdist]
      field_simp
      <;> ring
    unfold gaussianFree3 at hh
    calc
      _ = (2*Real.pi)^(-(3/2:ℝ))*heatScale (s^2)*Real.exp (-(dist x₂ (x₂+s • e))^2/(2*s^2)) := by rw [heq]; ring
      _ ≤ _ := (hh _ _).1
  · apply (hh _ _).2.trans
    gcongr _ * Real.exp ?_
    have htr := dist_triangle x₁ (x₂+s • e) x₂
    rw [dist_comm (x₂+s • e) x₂,hdist] at htr
    have hh' : dist x₁ x₂/2 ≤ dist x₁ (x₂+s • e) := by linarith [lt_of_lt_of_le hs (min_le_left _ _)]
    have hsq := pow_le_pow_left₀ (by positivity : 0≤dist x₁ x₂/2) hh' 2
    rw [show -((dist x₁ x₂ / 2)^2 / D) / s^2 = -((dist x₁ x₂ / 2)^2)/(D*s^2) by ring]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
end
end QMC
