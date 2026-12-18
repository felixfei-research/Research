import SylvesterSubbody

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def openSubbody (K : NormalBody) (a z s u : ℝ) : Set Plane :=
  K.carrier ∩ {p : Plane | 0 < p.2 ∧ p.2 < z} ∩ {p : Plane | 0 < s*(p.1-u-a*p.2)}

theorem openSubbody_measurable (K : NormalBody) (a z s u : ℝ) :
    MeasurableSet (openSubbody K a z s u) :=
  (K.compact.isClosed.measurableSet.inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).measurableSet).inter
    (isOpen_lt continuous_const (continuous_const.mul
      ((continuous_fst.sub continuous_const).sub (continuous_const.mul continuous_snd)))).measurableSet

theorem open_closed_ae (K : NormalBody) (a z s u : ℝ) (hs : s ≠ 0) :
    openSubbody K a z s u =ᵐ[(volume : Measure Plane)] closedSubbody K a z s u := by
  have h₁ : ∀ᵐ p : Plane ∂volume, p.2 ≠ 0 := ae_iff.mpr (by simpa using sameHeight_null (0,0))
  have h₂ : ∀ᵐ p : Plane ∂volume, p.2 ≠ z := ae_iff.mpr (by simpa using sameHeight_null (0,z))
  have h₃ : ∀ᵐ p : Plane ∂volume, p.1 ≠ u+a*p.2 := ae_iff.mpr (by simpa using graphLine_null a u)
  filter_upwards [h₁,h₂,h₃] with p hp hz hu
  apply propext
  change p ∈ openSubbody K a z s u ↔ p ∈ closedSubbody K a z s u
  constructor
  · intro hh
    exact ⟨⟨hh.1.1,hh.1.2.2.le⟩,(show 0 < s*(p.1-u-a*p.2) from hh.2).le⟩
  · intro hh
    refine ⟨⟨hh.1.1,lt_of_le_of_ne (K.heightBounds hh.1.1).1 hp.symm, lt_of_le_of_ne hh.1.2 hz⟩,?_⟩
    change 0 < s*(p.1-u-a*p.2)
    apply lt_of_le_of_ne (show 0 ≤ s*(p.1-u-a*p.2) from hh.2)
    intro he
    have hz := (mul_eq_zero.mp he.symm).resolve_left hs
    exact hu (by linarith)

theorem left_openSubbody (K : NormalBody) (a z : ℝ) :
    openSubbody K a z (-1) 0 = leftCap K.carrier a z := by
  ext p
  change ((_ ∧ _) ∧ 0 < (-1)*(p.1-0-a*p.2)) ↔ ((_ ∧ _) ∧ p.1 < a*p.2)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linarith⟩

theorem right_openSubbody (K : NormalBody) (a z : ℝ) :
    openSubbody K (a-1/z) z 1 1 = rightCap K.carrier a z := by
  ext p
  change ((_ ∧ _) ∧ 0 < 1*(p.1-1-(a-1/z)*p.2)) ↔ ((_ ∧ _) ∧ 1+(a-1/z)*p.2 < p.1)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linarith⟩

theorem normalize_both_caps (K : NormalBody) {a z : ℝ} (hz : 0 < z) (hzH : z ≤ K.height)
    (hp : a*z ∈ Ioo (K.left z) (K.right z)) :
    (∃ L : NormalBody, ∀ m, successProbability m (leftCap K.carrier a z) (0,0) (a*z,z) =
       successProbability m L.carrier (0,0) (1,0)) ∧
    (∃ R : NormalBody, ∀ m, successProbability m (rightCap K.carrier a z) (1,0) (a*z,z) =
       successProbability m R.carrier (0,0) (1,0)) := by
  have hA : ((0,0):Plane) ∈ K.carrier := (K.floor 0).mpr ⟨le_rfl,zero_le_one⟩
  have hB : ((1,0):Plane) ∈ K.carrier := (K.floor 1).mpr ⟨zero_le_one,le_rfl⟩
  have hP : (a*z,z) ∈ K.carrier := by
    change a*z ∈ K.slice z
    rw [(K.endpoints ⟨hz.le,hzH⟩).2.2]
    exact ⟨hp.1.le,hp.2.le⟩
  have za : (1/z)*z=1 := by field_simp
  have zb : 1+(a-1/z)*z=a*z := by nlinarith
  have hpL : 0 < volume (leftCap K.carrier a z) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hz (sub_pos.mpr hp.1)) (by norm_num)))
      (K.left_cap_area_lower hz hzH ⟨hp.1.le,hp.2.le⟩)
  have hpR : 0 < volume (rightCap K.carrier a z) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hz (sub_pos.mpr hp.2)) (by norm_num)))
      (K.right_cap_area_lower hz hzH ⟨hp.1.le,hp.2.le⟩)
  have hL := open_closed_ae K a z (-1) 0 (by norm_num)
  have hR := open_closed_ae K (a-1/z) z 1 1 (by norm_num)
  rw [left_openSubbody] at hL
  rw [right_openSubbody] at hR
  obtain ⟨L,hL'⟩ := subbody_prob_is_normal K hz (show (-1:ℝ) ≠ 0 by norm_num) hA
    (by simpa using hP) (measure_congr hL ▸ hpL.ne')
  obtain ⟨R,hR'⟩ := subbody_prob_is_normal K hz (show (1:ℝ) ≠ 0 by norm_num) hB
    (by simpa only [zb] using hP) (measure_congr hR ▸ hpR.ne')
  refine ⟨⟨L,fun m => ?_⟩,⟨R,fun m => ?_⟩⟩
  · rw [measure_ae_eq_preserves_success hL]
    simpa using hL' m
  · rw [measure_ae_eq_preserves_success hR]
    simpa only [zb] using hR' m

end SylvesterTriangle
