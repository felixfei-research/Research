import CHKPlanarInner
import CHKPlanarRay
import Mathlib.Algebra.Order.Floor.Ring
open scoped ENNReal
namespace CHKClock

noncomputable def wedgePlane (s t : ℝ) : ℝ × ℝ :=
  (s+t/2,t*Real.sqrt 3/2)

noncomputable def wedgePlaneRadius (s t : ℝ) : ℝ :=
  Real.sqrt ((wedgePlane s t).1^2 + (wedgePlane s t).2^2)

theorem wedgePlaneRadius_formula (s t : ℝ) :
    wedgePlaneRadius s t = Real.sqrt (s^2+t^2+s*t) := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  unfold wedgePlaneRadius wedgePlane
  congr 1
  dsimp
  linear_combination t^2/4*hs

noncomputable def wedgeNodalSample (R : ℝ) (v : ConeNode 2) : ℝ :=
  planarLogTrial R (Real.sqrt (radialSq v))

theorem actual_radial_sample_grounded {R : ℝ} (hR : 1<R) :
    grounded R (wedgeNodalSample R) := by
  constructor
  · simp [wedgeNodalSample,planarLogTrial,radialSq,displacementSq]
  · intro v hv
    have hl : R≤Real.sqrt (radialSq v) := by
      rw [← Real.sqrt_sq (zero_lt_one.trans hR).le]
      exact Real.sqrt_le_sqrt hv
    simp [wedgeNodalSample,planarLogTrial,not_le_of_gt (hR.trans_le hl),not_lt_of_ge hl]

noncomputable def wedgeInterpolant (u : ConeNode 2→ℝ) (s t : ℝ) : ℝ :=
  let x := ⌊s⌋₊
  let y := ⌊t⌋₊
  let σ := s-(x:ℝ)
  let τ := t-(y:ℝ)
  if σ+τ≤1 then
    (1-σ-τ)*u (pairNode x y) + σ*u (pairNode (x+1) y)+τ*u (pairNode x (y+1))
  else
    (σ+τ-1)*u (pairNode (x+1) (y+1))+(1-σ)*u (pairNode x (y+1))+(1-τ)*u (pairNode (x+1) y)

theorem interp_lattice_value (u : ConeNode 2→ℝ) (x y : ℕ) :
    wedgeInterpolant u x y = u (pairNode x y) := by
  simp [wedgeInterpolant]

theorem interp_uses_convex_face (u : ConeNode 2→ℝ) {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    let x := ⌊s⌋₊
    let y := ⌊t⌋₊
    ∃ a b c : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=1 ∧
      ((s-(x:ℝ))+(t-(y:ℝ))≤1 ∧
        wedgeInterpolant u s t =
          a*u (pairNode x y)+b*u (pairNode (x+1) y)+c*u (pairNode x (y+1)) ∨
       1<(s-(x:ℝ))+(t-(y:ℝ)) ∧
        wedgeInterpolant u s t =
          a*u (pairNode (x+1) (y+1))+b*u (pairNode x (y+1))+c*u (pairNode (x+1) y)) := by
  let x := ⌊s⌋₊
  let y := ⌊t⌋₊
  let σ := s-(x:ℝ)
  let τ := t-(y:ℝ)
  have hσ : 0≤σ := sub_nonneg.2 (Nat.floor_le hs)
  have hτ : 0≤τ := sub_nonneg.2 (Nat.floor_le ht)
  have hσ' : σ≤1 := by dsimp [σ,x]; linarith [Nat.lt_floor_add_one s]
  have hτ' : τ≤1 := by dsimp [τ,y]; linarith [Nat.lt_floor_add_one t]
  by_cases h : σ+τ≤1
  · refine ⟨1-σ-τ,σ,τ,by linarith,hσ,hτ,by ring,Or.inl ⟨h,?_⟩⟩
    unfold wedgeInterpolant
    exact if_pos h
  · refine ⟨σ+τ-1,1-σ,1-τ,by linarith [lt_of_not_ge h],by linarith,by linarith,
      by ring,Or.inr ⟨lt_of_not_ge h,?_⟩⟩
    unfold wedgeInterpolant
    exact if_neg h

end CHKClock
