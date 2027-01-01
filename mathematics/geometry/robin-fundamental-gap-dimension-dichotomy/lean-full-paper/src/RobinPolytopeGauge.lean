import RobinCrossCutRegion
import RobinSmoothGeometry
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1100000
def wallMax (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (z : Point dim) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j=>L j z/b j)
theorem wall_max_le (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (z : Point dim) (j : ι) :
    L j z/b j≤wallMax L b z := by unfold wallMax; exact Finset.le_sup' (fun j=>L j z/b j) (Finset.mem_univ j)
theorem wall_max_attained (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (z : Point dim) :
    ∃ j,L j z/b j=wallMax L b z := by
  obtain ⟨j,hj,he⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j=>L j z/b j)
  exact ⟨j,he.symm⟩
theorem wall_max_smul (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) {t : ℝ} (ht : 0≤t) (z : Point dim) :
    wallMax L b (t•z)=t*wallMax L b z := by
  obtain ⟨i,hi⟩:=wall_max_attained L b z
  obtain ⟨j,hj⟩:=wall_max_attained L b (t•z)
  apply le_antisymm
  · rw [←hj,map_smul,smul_eq_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (wall_max_le L b z j) ht
  · have H := wall_max_le L b (t•z) i
    rw [map_smul,smul_eq_mul,mul_div_assoc,hi] at H
    exact H

theorem polytope_wall_gauge (K : Region dim) (hc : (0 : Point dim)∈K.carrier)
    (L : ι→Point dim→L[ℝ]ℝ) (b : ι→ℝ) (hb : ∀ j,0<b j)
    (hK : K.carrier={z | ∀ j,L j z<b j}) (z : Point dim) :
    radialGauge K 0 z=wallMax L b z := by
  by_cases hz : z=0
  · subst z
    have H := radial_gauge_smul K 0 (r:=0) (by norm_num) (0:Point dim)
    have H' := wall_max_smul L b (t:=0) (by norm_num) (0:Point dim)
    simp only [zero_smul,zero_mul] at H H'
    exact H.trans H'.symm
  have hG := radial_gauge_pos K hc hz
  have he (t : ℝ) (ht : 0≤t) : t•z∈K.carrier ↔ t*radialGauge K 0 z<1 := by
    have H := SharpSteklov.steklov_gauge_interior K.convex.closure (by rwa [K.interiorClosure] : (0:Point dim)∈interior (closure K.carrier)) (z:=t•z)
    rw [K.interiorClosure,zero_add] at H
    rw [←H,show SharpSteklov.steklovGauge (closure K.carrier) 0 (t•z)=radialGauge K 0 (t•z) from rfl,radial_gauge_smul K 0 ht]
  have he' (t : ℝ) (ht : 0≤t) : t•z∈K.carrier ↔ t*wallMax L b z<1 := by
    rw [hK,←wall_max_smul L b ht]
    change (∀ j,L j (t•z)<b j)↔wallMax L b (t•z)<1
    constructor
    · intro H
      obtain ⟨j,hj⟩:=wall_max_attained L b (t•z)
      rw [←hj,div_lt_iff₀ (hb j),one_mul]
      exact H j
    · intro H j
      have H' := (wall_max_le L b (t•z) j).trans_lt H
      exact (div_lt_iff₀ (hb j)).mp H' |>.trans_eq (one_mul _)
  have eqTest (t : ℝ) (ht : 0≤t) : t*radialGauge K 0 z<1 ↔ t*wallMax L b z<1 :=
    (he t ht).symm.trans (he' t ht)
  have hW : 0<wallMax L b z := by
    by_contra! hn
    have H : (radialGauge K 0 z)⁻¹*wallMax L b z<1 :=
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hG.le) hn).trans_lt zero_lt_one
    have H' := (eqTest _ (inv_nonneg.mpr hG.le)).mpr H
    rw [inv_mul_cancel₀ hG.ne'] at H'
    exact (lt_irrefl _ H')
  apply le_antisymm
  · by_contra! hh
    have H : (radialGauge K 0 z)⁻¹*wallMax L b z<1 := by
      rw [←div_eq_inv_mul,div_lt_one hG]
      exact hh
    have H' := (eqTest _ (inv_nonneg.mpr hG.le)).mpr H
    rw [inv_mul_cancel₀ hG.ne'] at H'
    exact (lt_irrefl _ H')
  · by_contra! hh
    have H : (wallMax L b z)⁻¹*radialGauge K 0 z<1 := by
      rw [←div_eq_inv_mul,div_lt_one hW]
      exact hh
    have H' := (eqTest _ (inv_nonneg.mpr hW.le)).mp H
    rw [inv_mul_cancel₀ hW.ne'] at H'
    exact (lt_irrefl _ H')
#print axioms wall_max_attained
#print axioms wall_max_smul
#print axioms polytope_wall_gauge
end RobinFull
