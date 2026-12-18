import SylvesterFloor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

noncomputable section
namespace SylvesterFamily
open Set MeasureTheory
open scoped ENNReal

def P (e : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ e*p.1 ≤ (1-e)*p.2 + e^2}

def floorSegment (e : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 e ×ˢ ({0} : Set ℝ)

theorem P_floor (e : ℝ) (he : 0<e) (he' : e≤1) :
    P e ∩ {p : ℝ × ℝ | p.2 = 0} = floorSegment e := by
  ext p
  simp only [P,floorSegment,mem_inter_iff,mem_setOf_eq,mem_prod,mem_Icc,mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx,_,_,_,h⟩,hy⟩
    refine ⟨⟨hx,?_⟩,hy⟩
    rw [hy,mul_zero,zero_add,pow_two] at h
    exact le_of_not_gt (fun hn => (not_lt_of_ge h) (mul_lt_mul_of_pos_left hn he))
  · rintro ⟨⟨hx,hxe⟩,hy⟩
    refine ⟨⟨hx,hxe.trans he',by simp [hy],by simp [hy],?_⟩,hy⟩
    rw [hy,mul_zero,zero_add,pow_two]
    exact mul_le_mul_of_nonneg_left hxe he.le

theorem P_closed (e : ℝ) : IsClosed (P e) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_const).inter
          (isClosed_le (continuous_const.mul continuous_fst)
            ((continuous_const.mul continuous_snd).add continuous_const)))))

theorem P_subset_square (e : ℝ) : P e ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  intro p hp
  exact ⟨⟨hp.1,hp.2.1⟩,⟨hp.2.2.1,hp.2.2.2.1⟩⟩

theorem P_compact (e : ℝ) : IsCompact (P e) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (P_closed e) (P_subset_square e)

theorem P_convex (e : ℝ) : Convex ℝ (P e) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨x₀,x₁,x₂,x₃,x₄⟩
  rcases hy with ⟨y₀,y₁,y₂,y₃,y₄⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> change _ ≤ _ <;> dsimp
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left x₁ ha,mul_le_mul_of_nonneg_left y₁ hb]
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left x₃ ha,mul_le_mul_of_nonneg_left y₃ hb]
  · nlinarith [mul_le_mul_of_nonneg_left x₄ ha,mul_le_mul_of_nonneg_left y₄ hb]

def pentagonVertices (e : ℝ) : Set (ℝ × ℝ) := {(0,0),(e,0),(1,e),(1,1),(0,1)}

/-- Parameterized version of the published fixed-pencil hull identity. -/
theorem pentagon_exact (e : ℝ) (he0 : 0<e) (he1 : e<1) : P e = convexHull ℝ (pentagonVertices e) := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨hx0,hx1,hy0,hy1,hcross⟩
    let U := convexHull ℝ (pentagonVertices e)
    have hconv : Convex ℝ U := convex_convexHull _ _
    have hp (p : ℝ × ℝ) (h : p∈pentagonVertices e) : p∈U := subset_convexHull _ _ h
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
  · apply convexHull_min _ (P_convex e)
    intro p hp
    simp only [pentagonVertices,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,by nlinarith [sq_nonneg e]⟩
    · exact ⟨he0.le,he1.le,by norm_num,by norm_num,by nlinarith⟩
    · exact ⟨by norm_num,by norm_num,he0.le,he1.le,by nlinarith⟩
    · exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,by nlinarith [sq_nonneg (e-1)]⟩
    · exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,by nlinarith [sq_nonneg e]⟩


theorem common_rectangle (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    Icc (0:ℝ) 1 ×ˢ Icc (1/100:ℝ) 1 ⊆ P e := by
  intro p hp
  have H : e ≤ p.2 := he'.trans hp.2.1
  have A := mul_le_mul_of_nonneg_left hp.1.2 he.le
  have B := mul_le_mul_of_nonneg_left H (show 0≤1-e by linarith)
  exact ⟨hp.1.1,hp.1.2,he.le.trans H,hp.2.2,by nlinarith⟩

#print axioms pentagon_exact
end SylvesterFamily
