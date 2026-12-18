import RobinWeakWeighted
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

theorem abs_barycentric {a b u v : ℝ} (ha : 0≤a) (hb : 0≤b) :
    |a*u+b*v|≤a*|u|+b*|v| := by
  exact (abs_add_le _ _).trans_eq (by simp [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb])

theorem barycentric_strict {a b u v U V : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (hu : u<U) (hv : v<V) : a*u+b*v<a*U+b*V := by
  have ha' := mul_le_mul_of_nonneg_left hu.le ha
  have hb' := mul_le_mul_of_nonneg_left hv.le hb
  by_cases h : 0<a
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu h) hb'
  · exact add_lt_add_of_le_of_lt ha' (mul_lt_mul_of_pos_left hv (by linarith))

theorem thinCutCube_convex (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    Convex ℝ (thinCutCube k D ε) := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨hux,huy,hup,hum⟩
  rcases hv with ⟨hvx,hvy,hvp,hvm⟩
  have hshape : shape D (a*u.1+b*v.1) ≤ a*shape D u.1+b*shape D v.1 := by
    unfold shape
    have h := mul_le_mul_of_nonneg_left (abs_barycentric ha hb (u:=u.1) (v:=v.1))
      (show (0:ℝ)≤1/5 by norm_num)
    exact (div_le_div_of_nonneg_right h hD.le).trans_eq (by ring)
  have hc (f g : ℝ)
      (hf : |f|<ε*(2-shape D u.1)) (hg : |g|<ε*(2-shape D v.1)) :
      |a*f+b*g|<ε*(2-shape D (a*u.1+b*v.1)) := by
    have h := (abs_barycentric ha hb).trans_lt (barycentric_strict ha hb hab hf hg)
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hshape 2) hε.le
    apply h.trans_le
    linear_combination hh + (ε*2)*hab
  change |a*u.1+b*v.1|<D/2 ∧
    (∀ j : Fin (k+2), |(a • u.2+b • v.2) j|<ε) ∧
    |(a • u.2+b • v.2) 0+(a • u.2+b • v.2) 1| < ε*(2-shape D (a*u.1+b*v.1)) ∧
    |(a • u.2+b • v.2) 0-(a • u.2+b • v.2) 1| < ε*(2-shape D (a*u.1+b*v.1))
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine ⟨?_,?_,?_,?_⟩
  · have h := (abs_barycentric ha hb).trans_lt (barycentric_strict ha hb hab hux hvx)
    rwa [← add_mul,hab,one_mul] at h
  · intro j
    have h := (abs_barycentric ha hb).trans_lt (barycentric_strict ha hb hab (huy j) (hvy j))
    rwa [← add_mul,hab,one_mul] at h
  · convert hc _ _ hup hvp using 2 <;> ring
  · convert hc _ _ hum hvm using 2 <;> ring

theorem thinCutCube_isOpen (k : ℕ) (D ε : ℝ) : IsOpen (thinCutCube k D ε) := by
  have hx : IsOpen {z : ThinPoint k | |z.1|<D/2} := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hy (i : Fin (k+2)) : IsOpen {z : ThinPoint k | |z.2 i|<ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have hshape : Continuous (fun z : ThinPoint k => ε*(2-shape D z.1)) := by unfold shape; fun_prop
  have hp : IsOpen {z : ThinPoint k | |z.2 0+z.2 1|<ε*(2-shape D z.1)} := isOpen_lt (by fun_prop) hshape
  have hm : IsOpen {z : ThinPoint k | |z.2 0-z.2 1|<ε*(2-shape D z.1)} := isOpen_lt (by fun_prop) hshape
  have H : thinCutCube k D ε = {z : ThinPoint k | |z.1|<D/2} ∩
      (⋂ i : Fin (k+2), {z : ThinPoint k | |z.2 i|<ε}) ∩
      {z : ThinPoint k | |z.2 0+z.2 1|<ε*(2-shape D z.1)} ∩
      {z : ThinPoint k | |z.2 0-z.2 1|<ε*(2-shape D z.1)} := by
    ext z; simp [thinCutCube, and_assoc]
  rw [H]
  exact ((hx.inter (isOpen_iInter_of_finite hy)).inter hp).inter hm

noncomputable abbrev domainMeasure (k : ℕ) (D ε : ℝ) : Measure (ThinPoint k) :=
  (volume : Measure (ThinPoint k)).restrict (thinCutCube k D ε)

noncomputable def axialReflection (k : ℕ) : ThinPoint k ≃ᵐ ThinPoint k :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl _)

theorem axialReflection_apply (k : ℕ) (z : ThinPoint k) :
    axialReflection k z=(-z.1,z.2) := rfl

theorem axialReflection_volume (k : ℕ) :
    MeasurePreserving (axialReflection k) (volume : Measure (ThinPoint k)) volume := by
  refine ⟨(axialReflection k).measurable,?_⟩
  change Measure.map (Prod.map Neg.neg id) ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin (k+2))))) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_id,Measure.map_id]
  have h : Measure.map Neg.neg (volume : Measure ℝ)= (volume : Measure ℝ) := by
    simpa using (Measure.map_addHaar_smul (volume : Measure ℝ) (show (-1:ℝ)≠0 by norm_num))
  rw [h]; rfl

theorem axialReflection_domain (k : ℕ) (D ε : ℝ) :
    MeasurePreserving (axialReflection k) (domainMeasure k D ε) (domainMeasure k D ε) := by
  refine ⟨(axialReflection k).measurable,?_⟩
  have hS : (axialReflection k) ⁻¹' thinCutCube k D ε=thinCutCube k D ε := by
    ext z; exact thinCutCube_axial_reflection k z
  change Measure.map (axialReflection k) ((volume : Measure (ThinPoint k)).restrict (thinCutCube k D ε)) = _
  nth_rw 1 [←hS]
  rw [← (axialReflection k).measurableEmbedding.restrict_map,
    (axialReflection_volume k).map_eq]

end RobinThin
