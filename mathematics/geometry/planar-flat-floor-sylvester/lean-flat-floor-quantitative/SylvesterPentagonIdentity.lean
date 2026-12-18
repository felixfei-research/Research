import SylvesterGeometry

open Set MeasureTheory
namespace Sylvester
noncomputable section

def pentagonVertices : Set Pt := {(0,0),(e,0),(1,e),(1,1),(0,1)}

theorem pentagon_exact : P = convexHull ℝ pentagonVertices := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨hx0,hx1,hy0,hy1,hcross⟩
    let U := convexHull ℝ pentagonVertices
    have hconv : Convex ℝ U := convex_convexHull _ _
    have hp (p : Pt) (h : p∈pentagonVertices) : p∈U := subset_convexHull _ _ h
    have he0 : 0<e := by norm_num [e]
    have he1 : e<1 := by norm_num [e]
    have ht : (z.1,1)∈U := by
      have ht' := hconv (hp (0,1) (by simp [pentagonVertices])) (hp (1,1) (by simp [pentagonVertices]))
        (show 0≤1-z.1 by linarith) hx0 (show (1-z.1)+z.1=1 by ring)
      convert ht' using 1
      apply Prod.ext <;> simp <;> ring
    have bottom_data : ∃ y₀ : ℝ, y₀ ≤ z.2 ∧ y₀ < 1 ∧ (z.1,y₀)∈U := by
      by_cases hxe : z.1≤e
      · let t := z.1/e
        have ht0 : 0 ≤ t := div_nonneg hx0 he0.le
        have ht1 : t≤1 := (div_le_one he0).mpr hxe
        refine ⟨0,hy0,by norm_num,?_⟩
        have hb := hconv (hp (0,0) (by simp [pentagonVertices])) (hp (e,0) (by simp [pentagonVertices]))
          (show 0≤1-t by linarith) ht0 (show (1-t)+t=1 by ring)
        convert hb using 1
        apply Prod.ext
        · simp [t]; field_simp
        · simp
      · let t := (z.1-e)/(1-e)
        have hpos : 0 < 1-e := by linarith
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
        refine ⟨t*e,?_,?_,?_⟩
        · change ((z.1-e)/(1-e))*e ≤ z.2
          rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
          nlinarith
        · exact (mul_le_mul_of_nonneg_right ht1 he0.le).trans_lt (by simpa using he1)
        · have hb := hconv (hp (e,0) (by simp [pentagonVertices])) (hp (1,e) (by simp [pentagonVertices]))
            (show 0≤1-t by linarith) ht0 (show (1-t)+t=1 by ring)
          convert hb using 1
          apply Prod.ext
          · simp [t]; field_simp; ring
          · simp
    obtain ⟨y₀,hy₀,hy₀',hb⟩ := bottom_data
    let t := (z.2-y₀)/(1-y₀)
    have ht0 : 0≤t := div_nonneg (by linarith) (by linarith)
    have ht1 : t≤1 := (div_le_one (by linarith : 0<1-y₀)).mpr (by linarith)
    have hm := hconv hb ht (show 0≤1-t by linarith) ht0 (show (1-t)+t=1 by ring)
    convert hm using 1
    apply Prod.ext
    · simp; ring
    · simp [t]; field_simp [sub_ne_zero.mpr hy₀'.ne']; ring
  · apply convexHull_min _ p_convex
    intro p hp
    simp only [pentagonVertices,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [P,e]

#print axioms pentagon_exact
end
end Sylvester
