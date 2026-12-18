import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

open Set MeasureTheory
open scoped ENNReal
namespace Sylvester

abbrev Pt := ℝ × ℝ
noncomputable def e : ℝ := 1/100

def P : Set Pt := {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 ∧
  e*(z.1-e) ≤ (1-e)*z.2}

theorem p_closed : IsClosed P := by
  have h1 : IsClosed {z : Pt | (0:ℝ) ≤ z.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {z : Pt | z.1 ≤ (1:ℝ)} := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {z : Pt | (0:ℝ) ≤ z.2} := isClosed_le continuous_const continuous_snd
  have h4 : IsClosed {z : Pt | z.2 ≤ (1:ℝ)} := isClosed_le continuous_snd continuous_const
  have h5 : IsClosed {z : Pt | e*(z.1-e) ≤ (1-e)*z.2} :=
    isClosed_le (continuous_const.mul (continuous_fst.sub continuous_const))
      (continuous_const.mul continuous_snd)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem p_compact : IsCompact P := by
  have h : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  refine h.of_isClosed_subset p_closed ?_
  intro z h
  exact ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2.1⟩⟩

theorem p_convex : Convex ℝ P := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨x0,x1,x2,x3,x4⟩
  rcases hy with ⟨y0,y1,y2,y3,y4⟩
  change 0 ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ 1 ∧
    0 ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ 1 ∧
    e*(a*x.1+b*y.1-e) ≤ (1-e)*(a*x.2+b*y.2)
  unfold e at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · positivity
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr x1),mul_nonneg hb (sub_nonneg.mpr y1)]
  · positivity
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr x3),mul_nonneg hb (sub_nonneg.mpr y3)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr x4),mul_nonneg hb (sub_nonneg.mpr y4)]

theorem p_top : Icc (0:ℝ) 1 ×ˢ Icc e 1 ⊆ P := by
  intro z hz
  rcases hz with ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩
  refine ⟨h0,h1,?_,h3,?_⟩
  all_goals unfold e at *
  · linarith
  · linarith
  
theorem p_floor (x : ℝ) : (x,0) ∈ P ↔ x ∈ Icc 0 e := by
  simp only [P,mem_setOf_eq,mem_Icc]
  unfold e
  constructor
  · intro h; exact ⟨h.1,by linarith [h.2.2.2.2]⟩
  · intro h; exact ⟨h.1,by linarith [h.2],by norm_num,by norm_num,by linarith [h.2]⟩

noncomputable def planar : Measure Pt := (volume : Measure ℝ).prod (volume : Measure ℝ)

theorem p_mass_bounds : ENNReal.ofReal (1-e) ≤ planar P ∧ planar P ≤ 1 := by
  have h1 := measure_mono (μ:=planar) p_top
  have h2 := measure_mono (μ:=planar) (show P ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 by
    intro z hz
    exact ⟨⟨hz.1,hz.2.1⟩,⟨hz.2.2.1,hz.2.2.2.1⟩⟩)
  simp only [planar,Measure.prod_prod,Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul] at h1 h2
  exact ⟨h1,h2⟩

noncomputable def mass : ℝ := (planar P).toReal
theorem mass_pos : 0 < mass := by
  unfold mass
  apply ENNReal.toReal_pos
  · have h:=p_mass_bounds.1
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num [e])) h)
  · exact ne_of_lt (p_mass_bounds.2.trans_lt (by simp))
theorem mass_le : mass ≤ 1 := by
  unfold mass
  simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) p_mass_bounds.2


noncomputable def T : Pt → Pt := Prod.map (e⁻¹ * ·) ((e/mass) * ·)
noncomputable def Ti : Pt → Pt := Prod.map (e * ·) ((mass/e) * ·)

theorem epos : 0 < e := by norm_num [e]

theorem inverse_left (z : Pt) : Ti (T z) = z := by
  ext <;> simp only [Ti,T,Prod.map] <;> field_simp [epos.ne',mass_pos.ne']
theorem inverse_right (z : Pt) : T (Ti z) = z := by
  ext <;> simp only [Ti,T,Prod.map] <;> field_simp [epos.ne',mass_pos.ne']

noncomputable def K : Set Pt := T '' P
theorem k_eq_preimage : K = Ti ⁻¹' P := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa only [mem_preimage,inverse_left] using hu
  · intro h
    exact ⟨Ti z,h,inverse_right z⟩

theorem Tcont : Continuous T := by unfold T; fun_prop
theorem k_compact : IsCompact K := p_compact.image Tcont

theorem map_T : Measure.map T planar = ENNReal.ofReal mass • planar := by
  unfold T planar
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left (inv_ne_zero epos.ne'),
    Real.map_volume_mul_left (div_ne_zero epos.ne' mass_pos.ne'),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  simp only [inv_inv, abs_of_pos epos, inv_div, abs_of_pos (div_pos mass_pos epos)]
  rw [← ENNReal.ofReal_mul epos.le, show e*(mass/e)=mass by field_simp [epos.ne']]

theorem K_unit : planar K = 1 := by
  have hm : ENNReal.ofReal mass = planar P :=
    ENNReal.ofReal_toReal (ne_of_lt (p_mass_bounds.2.trans_lt (by simp)))
  have hpre : T ⁻¹' K = P := by
    rw [k_eq_preimage]
    ext z
    simp only [mem_preimage, inverse_left]
  have h := congrArg (fun μ : Measure Pt => μ K) map_T
  dsimp only at h
  rw [Measure.map_apply Tcont.measurable k_compact.isClosed.measurableSet,
    hpre, Measure.smul_apply, smul_eq_mul, ← hm] at h
  exact (ENNReal.mul_right_inj (ne_of_gt (ENNReal.ofReal_pos.mpr mass_pos))
    ENNReal.ofReal_ne_top).mp (by simpa using h.symm)


theorem K_convex : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  rw [k_eq_preimage] at *
  change Ti (a • x + b • y) ∈ P
  have h : Ti (a • x + b • y) = a • Ti x + b • Ti y := by
    ext <;> simp [Ti] <;> ring
  rw [h]
  exact p_convex hx hy ha hb hab

theorem K_upper (z : Pt) (hz : z ∈ K) : 0 ≤ z.2 := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact mul_nonneg (div_nonneg epos.le mass_pos.le) hx.2.2.1

theorem K_floor (x : ℝ) : (x,0) ∈ K ↔ x ∈ Icc 0 1 := by
  rw [k_eq_preimage]
  simp only [mem_preimage,Ti,Prod.map,mul_zero]
  rw [p_floor]
  constructor
  · rintro ⟨h₀,h₁⟩
    exact ⟨(by by_contra! hneg; exact (not_le_of_gt (mul_neg_of_pos_of_neg epos hneg)) h₀),
      (mul_le_mul_iff_right₀ epos).mp (by simpa using h₁ : e*x ≤ e*1)⟩
  · rintro ⟨h₀,h₁⟩
    exact ⟨mul_nonneg epos.le h₀, by simpa using mul_le_mul_of_nonneg_left h₁ epos.le⟩

def orient (a b c : Pt) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem orient_op_swap (a b c : Pt) : orient a b c = -orient a c b := by unfold orient; ring
theorem orient_cycle (a b c : Pt) : orient a b c = orient b c a := by unfold orient; ring
theorem orient_self_l (a b : Pt) : orient a b a = 0 := by simp [orient]
theorem orient_self_r (a b : Pt) : orient a b b = 0 := by unfold orient; ring

theorem orient_affine_right (a b x y : Pt) (s t : ℝ) (hst : s+t=1) :
    orient a b (s • x+t • y) = s*orient a b x+t*orient a b y := by
  simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination ((b.1-a.1)*a.2-(b.2-a.2)*a.1)*hst
  -- affine constant terms use s+t = 1

theorem support_frontier {a b : Pt} {S : Set Pt} (hb : b ∈ S) (hne : a ≠ b)
    (hside : ∀ z ∈ S, 0 ≤ orient a b z) : b ∈ frontier (convexHull ℝ S) := by
  have hconv : Convex ℝ {z | 0 ≤ orient a b z} := by
    intro x hx y hy s t hs ht hst
    change 0 ≤ orient a b (s • x+t • y)
    rw [orient_affine_right _ _ _ _ _ _ hst]
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  have hH : convexHull ℝ S ⊆ {z | 0 ≤ orient a b z} := convexHull_min hside hconv
  have hbH := subset_convexHull ℝ S hb
  refine ⟨subset_closure hbH, ?_⟩
  intro h
  have hh : convexHull ℝ S ∈ nhds b := mem_interior_iff_mem_nhds.mp h
  obtain ⟨r,hr,hrH⟩ := Metric.mem_nhds_iff.mp hh
  let v : Pt := (b.2-a.2, a.1-b.1)
  let t := r/(‖v‖+1)/2
  have ht : 0<t := by dsimp [t]; positivity
  have hv : 0 < (b.1-a.1)^2 + (b.2-a.2)^2 := by
    by_contra! hh
    have h1 : b.1=a.1 := by nlinarith [sq_nonneg (b.2-a.2)]
    have h2 : b.2=a.2 := by nlinarith [sq_nonneg (b.1-a.1)]
    exact hne (Prod.ext h1.symm h2.symm)
  have htnear : b + t • v ∈ Metric.ball b r := by
    rw [Metric.mem_ball,dist_eq_norm,add_comm b,add_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht]
    have he : t*(‖v‖+1)=r/2 := by dsimp [t]; field_simp
    nlinarith
  have hneg : orient a b (b+t • v) = -t*((b.1-a.1)^2+(b.2-a.2)^2) := by
    simp [orient,v]
    ring
  have htgood : 0 ≤ orient a b (b+t • v) := hH (hrH htnear)
  rw [hneg] at htgood
  linarith [mul_pos ht hv]


theorem affine_pos_mix (f : Pt → ℝ)
    (hf : ∀ x y : Pt, ∀ s t : ℝ, s+t=1 → f (s • x+t • y)=s*f x+t*f y)
    {x y : Pt} {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (hst : s+t=1)
    (hx : 0<f x) (hy : 0<f y) : 0 < f (s • x+t • y) := by
  rw [hf _ _ _ _ hst]
  by_cases h : s=0
  · have : t=1 := by linarith
    simpa [h,this]
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm h)) hx) (mul_nonneg ht hy.le)

theorem affine_rect (f : Pt → ℝ)
    (hf : ∀ x y : Pt, ∀ s t : ℝ, s+t=1 → f (s • x+t • y)=s*f x+t*f y)
    {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hpp : ∀ (s t : Bool), 0 < f (if s then b else a, if t then d else c))
    {z : Pt} (hz : z ∈ Icc a b ×ˢ Icc c d) : 0 < f z := by
  let s := (z.1-a)/(b-a)
  let t := (z.2-c)/(d-c)
  have hs : 0≤s := div_nonneg (sub_nonneg.mpr hz.1.1) (sub_pos.mpr hab).le
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hz.2.1) (sub_pos.mpr hcd).le
  have hs1 : s≤1 := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hz.1.2])
  have ht1 : t≤1 := (div_le_iff₀ (sub_pos.mpr hcd)).mpr (by linarith [hz.2.2])
  have h₁ : (1-s) • (a,c) + s • (b,c) = (z.1,c) := by
    ext <;> simp [s] <;> field_simp [sub_ne_zero.mpr hab.ne'] <;> ring
  have h₂ : (1-s) • (a,d) + s • (b,d) = (z.1,d) := by
    ext <;> simp [s] <;> field_simp [sub_ne_zero.mpr hab.ne'] <;> ring
  have h₃ : (1-t) • (z.1,c) + t • (z.1,d) = z := by
    ext <;> simp [t] <;> field_simp [sub_ne_zero.mpr hcd.ne'] <;> ring
  have hap (u : ℝ) (hfa : 0 < f (a,u)) (hfb : 0 < f (b,u)) :
      0 < f ((1-s) • (a,u) + s • (b,u)) :=
    affine_pos_mix f hf (sub_nonneg.mpr hs1) hs (by ring) hfa hfb
  have h₁p := hap c (hpp false false) (hpp true false)
  have h₂p := hap d (hpp false true) (hpp true true)
  rw [h₁] at h₁p
  rw [h₂] at h₂p
  rw [← h₃]
  exact affine_pos_mix f hf (sub_nonneg.mpr ht1) ht (by ring) h₁p h₂p

theorem orient_affine_left (a b x y : Pt) (s t : ℝ) (hst : s+t=1) :
    orient (s • x+t • y) a b = s*orient x a b+t*orient y a b := by
  rw [orient_cycle (s • x+t • y), orient_affine_right _ _ _ _ _ _ hst,
    ← orient_cycle x, ← orient_cycle y]

theorem orient_affine_mid (a b x y : Pt) (s t : ℝ) (hst : s+t=1) :
    orient a (s • x+t • y) b = s*orient a x b+t*orient a y b := by
  rw [← orient_cycle b, orient_affine_right _ _ _ _ _ _ hst,
    orient_cycle b a x, orient_cycle b a y]

theorem ordered_frontiers (o e a b c : Pt)
    (hoe : 0 < orient o e a)
    (hoa : 0 < orient o a b) (hob : 0 < orient o b c)
    (hea : 0 < orient e a b) (heb : 0 < orient e b c)
    (hec : 0 < orient e a c) (ht : 0 < orient a b c) :
    let S : Set Pt := {o,e,a,b,c}
    a ∈ frontier (convexHull ℝ S) ∧ b ∈ frontier (convexHull ℝ S) ∧
    c ∈ frontier (convexHull ℝ S) := by
  dsimp only
  have hne₁ : e ≠ a := by
    intro h; subst e; simpa [orient] using hea
  have hne₂ : a ≠ b := by
    intro h; subst b; simpa [orient] using ht
  have hne₃ : b ≠ c := by
    intro h; subst c; linarith [orient_self_r a b]
  refine ⟨support_frontier (by simp) hne₁ ?_, support_frontier (by simp) hne₂ ?_,
    support_frontier (by simp) hne₃ ?_⟩
  · intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact (orient_cycle z e a ▸ hoe).le
    · rw [orient_self_l]
    · rw [orient_self_r]
    · exact hea.le
    · exact hec.le
  · intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact (orient_cycle z a b ▸ hoa).le
    · exact (orient_cycle z a b ▸ hea).le
    · rw [orient_self_l]
    · rw [orient_self_r]
    · exact ht.le
  · intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact (orient_cycle z b c ▸ hob).le
    · exact (orient_cycle z b c ▸ heb).le
    · exact (orient_cycle z b c ▸ ht).le
    · rw [orient_self_l]
    · rw [orient_self_r]

end Sylvester
