import LiebActualPhysicalCoordinateReflection

/-! A continuous pair of actual Cartesian partial derivatives suffices to differentiate
the relative diagonal line, even though the graph approximation is specified
only by one-coordinate derivatives. The proof uses the actual two ordered
segment increments and a uniform local mean-value bound. -/
noncomputable section
open MeasureTheory Filter Set Topology Asymptotics
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_two_coordinate_relative_derivative
    (g : ℝ×ℝ→H) (D₁ D₂ : ℝ×ℝ→H)
    (h₁ : ∀ u v,HasDerivAt (fun z=>g (z,v)) (D₁ (u,v)) u)
    (h₂ : ∀ u v,HasDerivAt (fun z=>g (u,z)) (D₂ (u,v)) v)
    (c₁ : Continuous D₁) (c₂ : Continuous D₂) (c t : ℝ) :
    HasDerivAt (fun z=>g (c/2+z,c/2-z)) (D₁ (c/2+t,c/2-t)-D₂ (c/2+t,c/2-t)) t := by
  let u := c/2+t
  let v := c/2-t
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁,hδ₁,hc₁⟩ := Metric.continuousAt_iff.mp (c₁.continuousAt (x:=(u,v))) (ε/2) (by positivity)
  obtain ⟨δ₂,hδ₂,hc₂⟩ := Metric.continuousAt_iff.mp (c₂.continuousAt (x:=(u,v))) (ε/2) (by positivity)
  have hδ : 0<min δ₁ δ₂ := lt_min hδ₁ hδ₂
  filter_upwards [Metric.ball_mem_nhds t hδ] with z hz
  let h := z-t
  have hh : |h|<min δ₁ δ₂ := by simpa [Metric.mem_ball,Real.dist_eq,h] using hz
  have hcA (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ‖D₁ (u+h*s,v-h)-D₁ (u,v)‖ < ε/2 := by
    rw [←dist_eq_norm]
    apply hc₁
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    apply max_lt
    · rw [show u+h*s-u=h*s by ring,abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg h) hs.2).trans_lt (hh.trans_le (min_le_left _ _))
    · rw [show v-h-v= -h by ring,abs_neg]
      exact hh.trans_le (min_le_left _ _)
  have hcB (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ‖D₂ (u,v-h*s)-D₂ (u,v)‖ < ε/2 := by
    rw [←dist_eq_norm]
    apply hc₂
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_self,abs_zero]
    apply max_lt hδ₂
    rw [show v-h*s-v= -(h*s) by ring,abs_neg,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right (abs_nonneg h) hs.2).trans_lt (hh.trans_le (min_le_right _ _))
  let A := fun s : ℝ=>g (u+h*s,v-h)-(h*s) • D₁ (u,v)
  let B := fun s : ℝ=>g (u,v-h*s)-(-h*s) • D₂ (u,v)
  have hAd (s : ℝ) : HasDerivAt A (h • (D₁ (u+h*s,v-h)-D₁ (u,v))) s := by
    have hi := ((hasDerivAt_id s).const_mul h).const_add u
    have ha := (h₁ (u+h*s) (v-h)).scomp s hi
    have hb := ((hasDerivAt_id s).const_mul h).smul_const (D₁ (u,v))
    simpa [A,smul_sub] using ha.sub hb
  have hBd (s : ℝ) : HasDerivAt B ((-h) • (D₂ (u,v-h*s)-D₂ (u,v))) s := by
    have hi := ((hasDerivAt_id s).const_mul h).const_sub v
    have ha := (h₂ u (v-h*s)).scomp s hi
    have hb := ((hasDerivAt_id s).const_mul (-h)).smul_const (D₂ (u,v))
    convert ha.sub hb using 1 <;> simp [B,smul_sub]
  have hA := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=1) (C:=|h| *(ε/2)) (fun s _=>(hAd s).hasDerivWithinAt)
      (fun s hs=>by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hcA s ⟨hs.1,hs.2.le⟩).le (abs_nonneg _))
      1 (by norm_num)
  have hB := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=1) (C:=|h| *(ε/2)) (fun s _=>(hBd s).hasDerivWithinAt)
      (fun s hs=>by
        rw [norm_smul,Real.norm_eq_abs,abs_neg]
        exact mul_le_mul_of_nonneg_left (hcB s ⟨hs.1,hs.2.le⟩).le (abs_nonneg _))
      1 (by norm_num)
  have hsum := norm_add_le (A 1-A 0) (B 1-B 0)
  have heq : (A 1-A 0)+(B 1-B 0) =
      g (c/2+z,c/2-z)-g (c/2+t,c/2-t)-(z-t) • (D₁ (c/2+t,c/2-t)-D₂ (c/2+t,c/2-t)) := by
    have hu : u+h=c/2+z := by dsimp [u,h]; ring
    have hv : v-h=c/2-z := by dsimp [v,h]; ring
    change (A 1-A 0)+(B 1-B 0)=g (c/2+z,c/2-z)-g (u,v)-h • (D₁ (u,v)-D₂ (u,v))
    simp only [A,B,mul_one,mul_zero,add_zero,sub_zero,zero_smul,hu,hv,neg_smul,smul_sub]
    abel
  rw [heq] at hsum
  rw [Real.norm_eq_abs]
  calc
    _≤‖A 1-A 0‖+‖B 1-B 0‖ := hsum
    _≤ε * |z-t| := by dsimp [h] at hA hB; linarith only [hA,hB]
#print axioms actual_two_coordinate_relative_derivative
end LiebFiniteSpinSewing
