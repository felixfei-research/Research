import SylvesterNormalize

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def shearFrame (a z s : ℝ) (hz : z ≠ 0) (hs : s ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.2/z,s*(p.1-a*p.2))
  invFun p := (p.2/s+a*(z*p.1),z*p.1)
  left_inv := by intro p; apply Prod.ext <;>
      change _ = _ <;> simp [div_eq_mul_inv, mul_left_comm, mul_assoc,hz,hs] <;> field_simp <;> ring
  right_inv := by intro p; apply Prod.ext <;>
      change _ = _ <;> simp [div_eq_mul_inv, mul_left_comm, mul_assoc,hz,hs] <;> field_simp <;> ring
  map_add' := by intro p q; apply Prod.ext <;>
    first | (change (p.2+q.2)/z = p.2/z+q.2/z; ring) |
      (change s*((p.1+q.1)-a*(p.2+q.2))=s*(p.1-a*p.2)+s*(q.1-a*q.2); ring)
  map_smul' := by intro r p; apply Prod.ext <;>
    first | (change (r*p.2)/z = r*(p.2/z); ring) |
      (change s*(r*p.1-a*(r*p.2))=r*(s*(p.1-a*p.2)); ring)

def chart (a z s u : ℝ) (hz : z ≠ 0) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  (shearFrame a z s hz hs).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane (0,-s*u))

theorem chart_apply (a z s u : ℝ) (hz : z ≠ 0) (hs : s ≠ 0) (p : Plane) :
    chart a z s u hz hs p = (p.2/z,s*(p.1-u-a*p.2)) := by
  apply Prod.ext
  · change 0 + p.2/z = p.2/z; simp
  · change -s*u+s*(p.1-a*p.2)=s*(p.1-u-a*p.2); ring

def closedSubbody (K : NormalBody) (a z s u : ℝ) : Set Plane :=
  K.carrier ∩ {p : Plane | p.2 ≤ z} ∩ {p : Plane | 0 ≤ s*(p.1-u-a*p.2)}

theorem closedSubbody_compact (K : NormalBody) (a z s u : ℝ) :
    IsCompact (closedSubbody K a z s u) :=
  (K.compact.inter_right (isClosed_le continuous_snd continuous_const)).inter_right
    (isClosed_le continuous_const (continuous_const.mul
      ((continuous_fst.sub continuous_const).sub (continuous_const.mul continuous_snd))))

theorem closedSubbody_convex (K : NormalBody) (a z s u : ℝ) :
    Convex ℝ (closedSubbody K a z s u) := by
  rintro p hp q hq d e hd he hde
  have hy : d*p.2+e*q.2 ≤ z := by
    have hpd := mul_le_mul_of_nonneg_left (show p.2 ≤ z from hp.1.2) hd
    have hqe := mul_le_mul_of_nonneg_left (show q.2 ≤ z from hq.1.2) he
    nlinarith [congrArg (fun x : ℝ => x*z) hde]
  have hs : s*(0:ℝ) ≤ s*0 := le_rfl
  have hxp := mul_nonneg hd (show 0 ≤ s*(p.1-u-a*p.2) from hp.2)
  have hxq := mul_nonneg he (show 0 ≤ s*(q.1-u-a*q.2) from hq.2)
  change ((_ ∈ K.carrier ∧ _) ∧ _)
  refine ⟨⟨K.convex hp.1.1 hq.1.1 hd he hde,hy⟩,?_⟩
  change 0 ≤ s*((d*p.1+e*q.1)-u-a*(d*p.2+e*q.2))
  have hx : s*((d*p.1+e*q.1)-u-a*(d*p.2+e*q.2)) =
      d*(s*(p.1-u-a*p.2))+e*(s*(q.1-u-a*q.2)) := by
    linear_combination s*u*hde
  linarith

theorem subbody_chart_floor (K : NormalBody) {a z s u : ℝ} (hz : 0 < z) (hs : s ≠ 0)
    (hA : (u,0) ∈ K.carrier) (hB : (u+a*z,z) ∈ K.carrier) :
    ∀ x, (x,0) ∈ (chart a z s u hz.ne' hs) '' closedSubbody K a z s u ↔ x ∈ Icc 0 1 := by
  intro x
  constructor
  · rintro ⟨p,hp,he⟩
    rw [chart_apply] at he
    have hn := (K.heightBounds hp.1.1).1
    have hle : p.2 ≤ z := hp.1.2
    have hx : p.2/z=x := congrArg Prod.fst he
    exact ⟨hx ▸ div_nonneg hn hz.le,hx ▸ (div_le_one hz).2 hle⟩
  · intro hx
    let p : Plane := (u+a*(x*z), x*z)
    have he : (1-x) • ((u,0):Plane)+x • (u+a*z,z)=p := by
      apply Prod.ext <;> simp [p] <;> ring
    have hP := K.convex hA hB (sub_nonneg.mpr hx.2) hx.1 (show 1-x+x=1 by ring)
    refine ⟨p,⟨⟨he ▸ hP,?_⟩,?_⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_right hx.2 hz.le).trans_eq (one_mul _)
    · change 0 ≤ s*((u+a*(x*z))-u-a*(x*z))
      ring_nf
      exact le_rfl
    · rw [chart_apply]
      apply Prod.ext
      · exact mul_div_cancel_right₀ _ hz.ne'
      · change s*((u+a*(x*z))-u-a*(x*z)) = 0
        ring

theorem subbody_chart_up (K : NormalBody) {a z s u : ℝ} (hz : 0 < z) (hs : s ≠ 0) :
    ∀ p ∈ (chart a z s u hz.ne' hs) '' closedSubbody K a z s u, 0 ≤ p.2 := by
  rintro p ⟨q,hq,rfl⟩
  rw [chart_apply]
  exact hq.2

theorem subbody_prob_is_normal (K : NormalBody) {a z s u : ℝ} (hz : 0 < z) (hs : s ≠ 0)
    (hA : (u,0) ∈ K.carrier) (hB : (u+a*z,z) ∈ K.carrier)
    (hv : volume (closedSubbody K a z s u) ≠ 0) :
    ∃ N : NormalBody, ∀ m,
      successProbability m (closedSubbody K a z s u) (u,0) (u+a*z,z) =
        successProbability m N.carrier (0,0) (1,0) := by
  let T := closedSubbody K a z s u
  let e := chart a z s u hz.ne' hs
  let U := e '' T
  have hc : IsCompact T := closedSubbody_compact K a z s u
  have hcu : IsCompact U := hc.image (affineHomeo e).continuous
  have hvol : volume U ≠ 0 := by
    let f := (affineHomeo e).toMeasurableEquiv
    have hh := congrArg (fun (μ : Measure Plane) => μ (f '' T)) (affine_map_volume e)
    change (Measure.map f volume) (f '' T) = (ENNReal.ofReal |(LinearMap.det e.linear.toLinearMap)⁻¹| • (volume : Measure Plane)) (f '' T) at hh
    rw [MeasurableEquiv.map_apply,MeasurableEquiv.preimage_image,Measure.smul_apply,smul_eq_mul] at hh
    intro hz'
    change volume (f '' T)=0 at hz'
    rw [hz',mul_zero] at hh
    exact hv hh
  obtain ⟨N,_,_,_,_,hN⟩ := normalize_horizontal_exists U hcu
    ((closedSubbody_convex K a z s u).affine_image e.toAffineMap)
    hvol hcu.measure_ne_top (subbody_chart_up K hz hs) (subbody_chart_floor K hz hs hA hB)
  refine ⟨N,fun m => ?_⟩
  have hQ := affine_successProbability e m T hc.isClosed.measurableSet hv hc.measure_ne_top (u,0) (u+a*z,z)
  have h₁ : e (u,0)=(0,0) := by dsimp [e]; rw [chart_apply]; simp
  have h₂ : e (u+a*z,z)=(1,0) := by dsimp [e]; rw [chart_apply]; simp [hz.ne']
  rw [h₁,h₂] at hQ
  exact hQ.symm.trans (hN m)

end SylvesterTriangle
