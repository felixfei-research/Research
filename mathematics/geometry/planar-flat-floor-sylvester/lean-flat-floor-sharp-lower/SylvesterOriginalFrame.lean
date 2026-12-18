import SylvesterLowerInduction

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def det2 (v w : Plane) := v.1*w.2-v.2*w.1
def dot2 (v w : Plane) := v.1*w.1+v.2*w.2
def perp (v : Plane) : Plane := (-v.2,v.1)

theorem dot2_self_pos {v : Plane} (h : v ≠ 0) : 0 < dot2 v v := by
  dsimp [dot2]
  by_contra! q
  have h₁ : v.1=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have h₂ : v.2=0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  exact h (Prod.ext h₁ h₂)

def floorLinear (v : Plane) (s : ℝ) (hv : v ≠ 0) (hs : s ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun p := (dot2 v p/dot2 v v,s*det2 v p)
  invFun p := p.1 • v + (p.2/(s*dot2 v v)) • perp v
  left_inv := by
    intro p
    have hp : v.1^2+v.2^2 ≠ 0 := by
      have h := dot2_self_pos hv
      dsimp [dot2] at h
      exact ne_of_gt (by nlinarith [h])
    apply Prod.ext <;> simp [dot2,det2,perp] <;>
      field_simp [hs,show v.1*v.1+v.2*v.2 ≠ 0 from by simpa only [pow_two] using hp,hp] <;> ring
  right_inv := by
    intro p
    have hp : v.1^2+v.2^2 ≠ 0 := by
      have h := dot2_self_pos hv
      dsimp [dot2] at h
      exact ne_of_gt (by nlinarith [h])
    apply Prod.ext <;> simp [dot2,det2,perp] <;>
      field_simp [hs,show v.1*v.1+v.2*v.2 ≠ 0 from by simpa only [pow_two] using hp,hp] <;> ring
  map_add' := by
    intro p q
    apply Prod.ext <;> simp [dot2,det2] <;> ring
  map_smul' := by
    intro r p
    apply Prod.ext <;> simp [dot2,det2] <;> ring

def floorEquiv (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane (-A)).trans
    (floorLinear (B-A) s (sub_ne_zero.mpr (Ne.symm hAB)) hs).toAffineEquiv

theorem floorEquiv_apply (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0) (p : Plane) :
    floorEquiv A B s hAB hs p = (dot2 (B-A) (p-A)/dot2 (B-A) (B-A), s*det2 (B-A) (p-A)) := by
  change floorLinear (B-A) s (sub_ne_zero.mpr hAB.symm) hs (-A+p) = _
  rw [add_comm,← sub_eq_add_neg]
  rfl

theorem floorEquiv_A (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0) :
    floorEquiv A B s hAB hs A = 0 := by
  rw [floorEquiv_apply,sub_self]
  simp [dot2,det2]

theorem floorEquiv_B (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0) :
    floorEquiv A B s hAB hs B = (1,0) := by
  rw [floorEquiv_apply]
  apply Prod.ext
  · exact div_self (dot2_self_pos (sub_ne_zero.mpr hAB.symm)).ne'
  · dsimp [det2]
    ring

def originalFloorBody (K : Set Plane) (A B : Plane) (s : ℝ) : Prop :=
  (∀ p ∈ K, 0 ≤ s*det2 (B-A) (p-A)) ∧
  K ∩ {p | det2 (B-A) (p-A) = 0} = segment ℝ A B

theorem floorEquiv_segment (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0) :
    (floorEquiv A B s hAB hs) '' segment ℝ A B = {p : Plane | p.2=0 ∧ p.1 ∈ Icc 0 1} := by
  let e := floorEquiv A B s hAB hs
  have he := image_segment ℝ e.toAffineMap A B
  change e '' segment ℝ A B = segment ℝ (e A) (e B) at he
  change e '' segment ℝ A B = _
  rw [he,floorEquiv_A,floorEquiv_B,segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    have de : AffineMap.lineMap (0:Plane) (1,0) t=(t,0) := by simp [AffineMap.lineMap_apply_module]
    rw [de]
    exact ⟨rfl,ht⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨p.1,h₂,?_⟩
    have de : AffineMap.lineMap (0:Plane) (1,0) p.1=(p.1,0) := by simp [AffineMap.lineMap_apply_module]
    rw [de]
    exact Prod.ext rfl h₁.symm

theorem original_body_chart (K : Set Plane) (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0)
    (hFloor : originalFloorBody K A B s) :
    let e := floorEquiv A B s hAB hs
    (∀ p ∈ e '' K, 0 ≤ p.2) ∧ (∀ x, (x,0) ∈ e '' K ↔ x ∈ Icc 0 1) := by
  intro e
  constructor
  · rintro p ⟨q,hq,rfl⟩
    change 0 ≤ (floorEquiv A B s hAB hs q).2
    rw [floorEquiv_apply]
    exact hFloor.1 q hq
  · intro x
    constructor
    · rintro ⟨p,hp,he⟩
      have hzero : det2 (B-A) (p-A)=0 := by
        change floorEquiv A B s hAB hs p=(x,0) at he
        rw [floorEquiv_apply] at he
        exact (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left hs
      have hm : (x,0) ∈ e '' segment ℝ A B := by
        rw [← hFloor.2]
        exact ⟨p,⟨hp,hzero⟩,he⟩
      rw [show e '' (segment ℝ A B) = _ from floorEquiv_segment A B s hAB hs] at hm
      exact hm.2
    · intro hx'
      have hm : (x,0) ∈ e '' segment ℝ A B := by
        rw [show e '' (segment ℝ A B) = _ from floorEquiv_segment A B s hAB hs]
        exact ⟨rfl,hx'⟩
      rw [← hFloor.2] at hm
      rcases hm with ⟨p,hp,he⟩
      exact ⟨p,hp.1,he⟩

theorem original_body_normalize (K : Set Plane) (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0)
    (hK : IsCompact K) (hconv : Convex ℝ K) (hvol : volume K ≠ 0)
    (hFloor : originalFloorBody K A B s) :
    ∃ N : NormalBody, ∃ e : Plane ≃ᵃ[ℝ] Plane, N.carrier = e '' K ∧
        e A = (0,0) ∧ e B = (1,0) ∧
      ∀ m, successProbability m K A B = successProbability m N.carrier (0,0) (1,0) := by
  let e₀ := floorEquiv A B s hAB hs
  let U := e₀ '' K
  let f := (affineHomeo e₀).toMeasurableEquiv
  have hcu : IsCompact U := hK.image (affineHomeo e₀).continuous
  have hv : volume U ≠ 0 := by
    have h := congrArg (fun (μ : Measure Plane) => μ (f '' K)) (affine_map_volume e₀)
    change (Measure.map f volume) (f '' K) =
      (ENNReal.ofReal |(LinearMap.det e₀.linear.toLinearMap)⁻¹| • (volume : Measure Plane)) (f '' K) at h
    rw [MeasurableEquiv.map_apply,MeasurableEquiv.preimage_image,Measure.smul_apply,smul_eq_mul] at h
    intro hz
    change volume (f '' K)=0 at hz
    rw [hz,mul_zero] at h
    exact hvol h
  have hchart := original_body_chart K A B s hAB hs hFloor
  obtain ⟨N,e,hN,hA,hB,hprob⟩ := normalize_horizontal_exists U hcu
    (hconv.affine_image e₀.toAffineMap) hv hcu.measure_ne_top hchart.1 hchart.2
  refine ⟨N,e₀.trans e,?_ ,?_ ,?_ ,fun m => ?_⟩
  · rw [hN]; exact image_image e e₀ K
  · change e (e₀ A) = (0,0)
    rw [show e₀ A=(0,0) from floorEquiv_A _ _ _ _ _,hA]
  · change e (e₀ B) = (1,0)
    rw [show e₀ B=(1,0) from floorEquiv_B _ _ _ _ _,hB]
  · have hh := affine_successProbability e₀ m K hK.isClosed.measurableSet hvol hK.measure_ne_top A B
    rw [show e₀ A=(0,0) from floorEquiv_A _ _ _ _ _,show e₀ B=(1,0) from floorEquiv_B _ _ _ _ _] at hh
    exact hh.symm.trans (hprob m)

theorem original_flat_floor_lower (K : Set Plane) (A B : Plane) (s : ℝ) (hAB : A ≠ B) (hs : s ≠ 0)
    (hK : IsCompact K) (hconv : Convex ℝ K) (hvol : volume K ≠ 0)
    (hFloor : originalFloorBody K A B s) (m : ℕ) :
    t m ≤ successProbability m K A B := by
  obtain ⟨N,e,_,_,_,h⟩ := original_body_normalize K A B s hAB hs hK hconv hvol hFloor
  rw [h m]
  exact normalized_flat_floor_lower m N
end SylvesterTriangle
#print axioms SylvesterTriangle.original_flat_floor_lower
