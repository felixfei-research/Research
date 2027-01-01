import RobinPolytopeActiveNormal
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1000000
theorem finite_wall_variation (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (hb : ∀ j,0<b j)
    (z : Point dim) {g s : ℝ} (hg : wallMax L b z=g)
    (ha : ∀ j,L j z/b j=g→v j/b j=s) :
    ∀ᶠ t : ℝ in 𝓝 0,wallMax L (fun j=>b j+t*v j) z=g/(1+t*s) := by
  have H (j : ι) : ∀ᶠ t : ℝ in 𝓝 0,L j z/(b j+t*v j)≤g/(1+t*s) := by
    by_cases h : L j z/b j=g
    · have h' := ha j h
      have he (t : ℝ) : L j z/(b j+t*v j)=g/(1+t*s) := by
        have H1 := (div_eq_iff (hb j).ne').mp h
        have H2 := (div_eq_iff (hb j).ne').mp h'
        rw [H1,H2,show b j+t*(s*b j)=(1+t*s)*b j by ring,mul_div_mul_right _ _ (hb j).ne']
      exact Eventually.of_forall fun t=>(he t).le
    · have hlt := lt_of_le_of_ne ((wall_max_le L b z j).trans_eq hg) h
      have h1 : ContinuousAt (fun t : ℝ=>L j z/(b j+t*v j)) 0 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        simp [(hb j).ne']
      have h2 : ContinuousAt (fun t : ℝ=>g/(1+t*s)) 0 := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        norm_num
      have H := h1.tendsto.eventually_lt h2.tendsto (by simpa using hlt)
      exact H.mono fun t ht=>ht.le
  have H' : ∀ᶠ t : ℝ in 𝓝 0,∀ j,L j z/(b j+t*v j)≤g/(1+t*s) := by
    rw [Filter.eventually_all]
    exact H
  obtain ⟨i,hi⟩ := wall_max_attained L b z
  rw [hg] at hi
  have hvi := ha i hi
  filter_upwards [H'] with t ht
  apply le_antisymm
  · obtain ⟨j,hj⟩ := wall_max_attained L (fun j=>b j+t*v j) z
    rw [←hj]
    exact ht j
  · have H1 := (div_eq_iff (hb i).ne').mp hi
    have H2 := (div_eq_iff (hb i).ne').mp hvi
    have he : L i z/(b i+t*v i)=g/(1+t*s) := by
      rw [H1,H2,show b i+t*(s*b i)=(1+t*s)*b i by ring,mul_div_mul_right _ _ (hb i).ne']
    rw [←he]
    exact wall_max_le L (fun j=>b j+t*v j) z i
#print axioms finite_wall_variation
end RobinFull
