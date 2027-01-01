import RobinDivergentPotential
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1500000
def potentialRadiusSet (V : ℝ→ℝ) (m : ℝ) :=
    (fun x=>|x-m|) '' {x∈Ioo (0:ℝ) 1 | |x-m| ^2*V x≤1}
def potentialRadius (V : ℝ→ℝ) (m : ℝ) := sSup (potentialRadiusSet V m)
theorem potential_radius_nonempty {V : ℝ→ℝ} {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    (potentialRadiusSet V m).Nonempty := by
  refine ⟨0,m,⟨hm,?_⟩,by simp⟩
  simp
theorem potential_radius_bdd {V : ℝ→ℝ} {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    BddAbove (potentialRadiusSet V m) := by
  refine ⟨1,?_⟩
  rintro r ⟨x,hx,rfl⟩
  exact abs_le.mpr ⟨by linarith [hx.1.1,hm.2],by linarith [hx.1.2,hm.1]⟩
theorem potential_radius_le_one {V : ℝ→ℝ} {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) : potentialRadius V m≤1 :=
  by
  apply csSup_le (potential_radius_nonempty hm)
  rintro r ⟨x,hx,rfl⟩
  exact abs_le.mpr ⟨by linarith [hx.1.1,hm.2],by linarith [hx.1.2,hm.1]⟩
theorem potential_radius_pos {V : ℝ→ℝ} {m : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (hC : ContinuousAt V m) (h0 : V m=0) : 0<potentialRadius V m := by
  have hN : {x|V x<1}∈𝓝 m:=hC.eventually_lt continuousAt_const (by rw [h0];norm_num)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp (inter_mem hN (Ioo_mem_nhds hm.1 hm.2))
  let t:=min (r/2) (1/2)
  have ht : 0<t:=lt_min (by positivity) (by norm_num)
  have htr : t<r:=(min_le_left _ _).trans_lt (by linarith)
  have ht1 : t≤1/2:=min_le_right _ _
  have hM : m+t∈Metric.ball m r:=by rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos ht];exact htr
  have hmem:=hR hM
  have hQ : |m+t-m| ^2*V (m+t)≤1 := by
    rw [add_sub_cancel_left,abs_of_pos ht]
    calc
      _≤t^2*1:=mul_le_mul_of_nonneg_left hmem.1.le (sq_nonneg _)
      _≤1:=by nlinarith
  have hL : |m+t-m| ≤potentialRadius V m:=le_csSup (potential_radius_bdd hm) ⟨_,⟨hmem.2,hQ⟩,rfl⟩
  rw [add_sub_cancel_left,abs_of_pos ht] at hL
  exact ht.trans_le hL
theorem potential_radius_outside {V : ℝ→ℝ} {m x : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) (h : potentialRadius V m< |x-m|) : 1< |x-m| ^2*V x := by
  by_contra! hQ
  exact (not_le_of_gt h) (le_csSup (potential_radius_bdd hm) ⟨x,⟨hx,hQ⟩,rfl⟩)
theorem potential_radius_core {V : ℝ→ℝ} {m : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (hR : 0<potentialRadius V m) (hV : ConvexOn ℝ (Ioo (0:ℝ) 1) V) (h0:V m=0) :
    ∃ x∈Ioo (0:ℝ) 1,potentialRadius V m/2< |x-m| ∧ |x-m| ≤potentialRadius V m ∧
      ∀ t∈uIcc m x,(potentialRadius V m)^2*V t≤4 := by
  obtain ⟨r,⟨x,hx,rfl⟩,hD⟩:=exists_lt_of_lt_csSup (potential_radius_nonempty hm) (show potentialRadius V m/2<potentialRadius V m by linarith)
  have hDist : |x-m| ≤potentialRadius V m:=le_csSup (potential_radius_bdd hm) ⟨x,hx,rfl⟩
  refine ⟨x,hx.1,hD,hDist,?_⟩
  have hD0 : 0< |x-m|:= (by positivity : 0<potentialRadius V m/2).trans hD
  have hX : x≠m:=by intro he;rw [he,sub_self,abs_zero] at hD0;exact (lt_irrefl 0 hD0)
  intro t ht
  let a:=(t-m)/(x-m)
  have hA : 0≤a ∧ a≤1 := by
    rw [uIcc] at ht
    rcases lt_or_gt_of_ne hX with hlt|hgt
    · rw [min_eq_right hlt.le,max_eq_left hlt.le] at ht
      exact ⟨(le_div_iff_of_neg (sub_neg.mpr hlt)).mpr (by linarith [ht.2]),
        (div_le_iff_of_neg (sub_neg.mpr hlt)).mpr (by linarith [ht.1])⟩
    · rw [min_eq_left hgt.le,max_eq_right hgt.le] at ht
      exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hgt.le),
        (div_le_iff₀ (sub_pos.mpr hgt)).mpr (by linarith [ht.2])⟩
  have hEq : (1-a)*m+a*x=t := by dsimp [a];field_simp [sub_ne_zero.mpr hX];ring
  have H:=hV.2 hm hx.1 (sub_nonneg.mpr hA.2) hA.1 (show 1-a+a=1 by ring)
  simp only [smul_eq_mul] at H
  rw [hEq,h0,mul_zero,zero_add] at H
  have hScale : (potentialRadius V m)^2≤4*|x-m| ^2:=by nlinarith
  by_cases hpos:0≤V x
  · have h1 : V t≤V x:=H.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hA.2) hpos])
    calc
      _≤(potentialRadius V m)^2*V x:=mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _≤(4*|x-m| ^2)*V x:=mul_le_mul_of_nonneg_right hScale hpos
      _≤4:=by linarith [hx.2]
  · have h1:V t≤0:=H.trans (mul_nonpos_of_nonneg_of_nonpos hA.1 (le_of_not_ge hpos))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1).trans (by norm_num)
#print axioms potential_radius_nonempty
#print axioms potential_radius_bdd
#print axioms potential_radius_le_one
#print axioms potential_radius_pos
#print axioms potential_radius_outside
#print axioms potential_radius_core
end RobinFull
