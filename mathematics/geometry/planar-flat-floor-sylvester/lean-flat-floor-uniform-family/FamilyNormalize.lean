import FamilyPentagon
import SylvesterQuantBridge

noncomputable section
namespace SylvesterFamily
open Set MeasureTheory
open scoped ENNReal

abbrev Pt := ℝ × ℝ
abbrev Sample := Fin 3 → Pt
abbrev planar := Sylvester.planar

def mass (e : ℝ) : ℝ := (planar (P e)).toReal

theorem mass_bounds (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    ENNReal.ofReal (99/100) ≤ planar (P e) ∧ planar (P e) ≤ 1 := by
  have h1 := measure_mono (μ:=planar) (common_rectangle e he he')
  have h2 := measure_mono (μ:=planar) (P_subset_square e)
  simp only [Sylvester.planar,Measure.prod_prod,Real.volume_Icc,sub_zero,
    ENNReal.ofReal_one,one_mul] at h1 h2
  exact ⟨by convert h1 using 2 <;> norm_num,h2⟩

theorem mass_pos (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) : 0<mass e := by
  obtain ⟨a,b⟩ := mass_bounds e he he'
  exact ENNReal.toReal_pos (ne_of_gt ((ENNReal.ofReal_pos.mpr (by norm_num)).trans_le a))
    (ne_of_lt (b.trans_lt ENNReal.one_lt_top))

theorem mass_ofReal (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) : ENNReal.ofReal (mass e)=planar (P e) :=
  ENNReal.ofReal_toReal (ne_of_lt ((mass_bounds e he he').2.trans_lt ENNReal.one_lt_top))

def N (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) : Pt ≃ₜ Pt :=
  (Homeomorph.smulOfNeZero (α:=ℝ) e⁻¹ (inv_ne_zero he.ne')).prodCongr
    (Homeomorph.smulOfNeZero (α:=ℝ) (e/mass e) (div_ne_zero he.ne' (mass_pos e he he').ne'))

theorem N_apply (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) (z : Pt) :
    N e he he' z = (e⁻¹*z.1,(e/mass e)*z.2) := rfl

def K (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) := N e he he' '' P e

theorem N_floor (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    N e he he' '' floorSegment e = Sylvester.floorSet := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨⟨ha,hb⟩,hc⟩ := hp
    change 0≤p.1 at ha
    change p.1≤e at hb
    change p.2=0 at hc
    change N e he he' p ∈ Icc (0:ℝ) 1 ×ˢ ({0}:Set ℝ)
    rw [N_apply]
    refine ⟨⟨mul_nonneg (inv_nonneg.mpr he.le) ha,?_⟩,?_⟩
    · calc
        _ ≤ e⁻¹*e := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr he.le)
        _ = _ := inv_mul_cancel₀ he.ne'
    · simp [hc]
  · rintro ⟨⟨ha,hb⟩,hc⟩
    change z.2=0 at hc
    refine ⟨(e*z.1,0),⟨⟨mul_nonneg he.le ha,?_⟩,rfl⟩,?_⟩
    · simpa using mul_le_mul_of_nonneg_left hb he.le
    · rw [N_apply]
      exact Prod.ext (by dsimp; field_simp) (by simpa using hc.symm)

theorem N_linear (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) : IsLinearMap ℝ (N e he he') := by
  constructor
  · intro x y
    simp only [N_apply,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
    congr 1 <;> ring
  · intro c x
    apply Prod.ext
    · change e⁻¹*(c*x.1) = c*(e⁻¹*x.1); ring
    · change (e/mass e)*(c*x.2) = c*((e/mass e)*x.2); ring

theorem map_N (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    planar.map (N e he he') = ENNReal.ofReal (mass e) • planar := by
  change Measure.map (Prod.map (e⁻¹ * ·) ((e/mass e) * ·)) planar = _
  change Measure.map _ ((volume : Measure ℝ).prod (volume : Measure ℝ)) = _ • ((volume : Measure ℝ).prod (volume : Measure ℝ))
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left (inv_ne_zero he.ne'),
    Real.map_volume_mul_left (div_ne_zero he.ne' (mass_pos e he he').ne'),
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  simp only [inv_inv,abs_of_pos he,inv_div,abs_of_pos (div_pos (mass_pos e he he') he)]
  rw [← ENNReal.ofReal_mul he.le,show e*(mass e/e)=mass e by field_simp]

theorem K_unit (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) : planar (K e he he') = 1 := by
  have hK : IsCompact (K e he he') := (P_compact e).image (N e he he').continuous
  have h := congrArg (fun μ : Measure Pt => μ (K e he he')) (map_N e he he')
  dsimp only at h
  rw [Measure.map_apply (N e he he').continuous.measurable hK.isClosed.measurableSet,
    Measure.smul_apply,smul_eq_mul] at h
  have X : N e he he' ⁻¹' K e he he' = P e := Set.preimage_image_eq _ (N e he he').injective
  rw [X,← mass_ofReal e he he'] at h
  exact (ENNReal.mul_right_inj (ne_of_gt (ENNReal.ofReal_pos.mpr (mass_pos e he he')))
    ENNReal.ofReal_ne_top).mp (by simpa using h.symm)

theorem K_floor (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    K e he he' ∩ {z : Pt | z.2=0} = Sylvester.floorSet := by
  rw [← N_floor e he he',← P_floor e he (by linarith : e≤1)]
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hzero⟩
    change (N e he he' x).2=0 at hzero
    rw [N_apply] at hzero
    change (e/mass e)*x.2=0 at hzero
    rw [mul_eq_zero] at hzero
    have hy := hzero.resolve_left (div_ne_zero he.ne' (mass_pos e he he').ne')
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rintro ⟨x,⟨hx,hzero⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by change (N e he he' x).2=0; rw [N_apply]; simp [show x.2=0 from hzero]⟩

def rawEvent (e : ℝ) : Set Sample :=
  {z | ∀ i, z i ∈ frontier (convexHull ℝ (floorSegment e ∪ Set.range z))}

theorem event_map_iff (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) (z : Sample) :
    z ∈ rawEvent e ↔ Sylvester.floorEvent (fun i => N e he he' (z i)) := by
  unfold rawEvent Sylvester.floorEvent
  have EH : N e he he' '' convexHull ℝ (floorSegment e ∪ Set.range z) =
    convexHull ℝ (Sylvester.floorSet ∪ Set.range (fun i => N e he he' (z i))) := by
    rw [(N_linear e he he').image_convexHull,Set.image_union,N_floor]
    congr 2
    ext p
    simp only [Set.mem_image,Set.mem_range]
    exact ⟨fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨z i,⟨i,rfl⟩,h⟩⟩
  have J := (N e he he').image_frontier (convexHull ℝ (floorSegment e ∪ Set.range z))
  rw [EH] at J
  change (∀ i, z i ∈ frontier (convexHull ℝ (floorSegment e ∪ range z))) ↔ _
  simp only [← J, (N e he he').injective.mem_set_image]

theorem rawEvent_measurable (e : ℝ) (he : 0<e) (he' : e≤(1/100:ℝ)) :
    MeasurableSet (rawEvent e) := by
  have H : rawEvent e = (fun z : Sample => fun i => N e he he' (z i)) ⁻¹' Sylvester.fullEvent := by
    ext z
    exact (event_map_iff e he he' z).trans (Sylvester.fullEvent_eq _).symm
  rw [H]
  exact Sylvester.fullEvent_measurable.preimage (measurable_pi_lambda _ fun i =>
    (N e he he').continuous.measurable.comp (measurable_pi_apply i))

#print axioms rawEvent_measurable
#print axioms K_unit
end SylvesterFamily
