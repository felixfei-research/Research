import CircleDegree
open Real MeasureTheory Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace VirasoroCircleLift

theorem continuous_integer_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {d : X → ℝ} (hd : Continuous d) (hi : ∀ x, ∃ k : ℤ, d x = k) (x y : X) : d x = d y := by
  have hconn : IsPreconnected (Set.range d) := isPreconnected_range hd
  have hm (a b : X) (hab : d a < d b) : False := by
    obtain ⟨i,hi'⟩ := hi a
    obtain ⟨j,hj'⟩ := hi b
    have hij : i<j := Int.cast_lt.mp (hi'.symm.trans_lt (hab.trans_le hj'.le))
    have hmem : (i:ℝ)+1/2 ∈ Icc (d a) (d b) := by
      have H : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1≤j by omega)
      rw [hi',hj']; exact ⟨by linarith, by linarith⟩
    obtain ⟨z,hz⟩ := hconn.ordConnected.out (mem_range_self a) (mem_range_self b) hmem
    obtain ⟨k,hk⟩ := hi z
    rw [hk] at hz
    have h1 : i < k := Int.cast_lt.mp (show (i:ℝ) < (k:ℝ) by rw [hz]; linarith)
    have h2 : k < i+1 := Int.cast_lt.mp (show (k:ℝ) < ((i+1:ℤ):ℝ) by push_cast; rw [hz]; linarith)
    omega
  exact le_antisymm (le_of_not_gt (hm y x)) (le_of_not_gt (hm x y))

theorem unique_angle_up_to_deck {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (he : ∀ x, Circle.exp (a x) = Circle.exp (b x)) (x₀ : X) :
    ∃ k : ℤ, ∀ x, a x = b x+k*turn := by
  let d := fun x => (a x-b x)/turn
  have ht : 0 < turn := by unfold turn; positivity
  have hd : Continuous d := (ha.sub hb).div_const _
  have hi (x : X) : ∃ k : ℤ, d x = k := by
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (he x)
    refine ⟨k, (div_eq_iff ht.ne').mpr ?_⟩
    change a x = b x+(k:ℝ)*turn at hk
    linarith
  obtain ⟨k,hk⟩ := hi x₀
  refine ⟨k, fun x => ?_⟩
  have hh := (continuous_integer_const hd hi x x₀).trans hk
  exact sub_eq_iff_eq_add'.mp ((div_eq_iff ht.ne').mp hh)

theorem translate_lift_zsmul {a : ℝ → ℝ} (ha : ∀ x, a (x+turn) = a x+turn)
    (k : ℤ) (x : ℝ) : a (x+k*turn) = a x+k*turn := by
  have hp : Periodic (fun x => a x-x) turn := fun x => by simp only [ha]; ring
  have H := hp.zsmul k x
  change a (x+k • turn)-(x+k • turn)=a x-x at H
  rw [zsmul_eq_mul] at H
  linarith

/-- The inverse of the lifted orientation-preserving map can be built
jointly smoothly from the genuine inverse circle family. -/
theorem familyAngle_smooth_inverse {f fInv : ℝ → Circle → Circle}
    (hli : ∀ t, LeftInverse (fInv t) (f t))
    (hri : ∀ t, RightInverse (fInv t) (f t))
    (hRe : ContDiff ℝ ∞ (sphereRe f)) (hIm : ContDiff ℝ ∞ (sphereIm f))
    (hiRe : ContDiff ℝ ∞ (sphereRe fInv)) (hiIm : ContDiff ℝ ∞ (sphereIm fInv))
    (hp : ∀ t x, 0 < familySpeed f (t,x)) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t, LeftInverse (fun x => ψ (t,x)) (fun x => familyAngle f (t,x))) ∧
      (∀ t, RightInverse (fun x => ψ (t,x)) (fun x => familyAngle f (t,x))) := by
  let L := familyAngle f
  let R := familyAngle fInv
  let A : ℝ × ℝ → ℝ := fun q => L (q.1,R q)
  let B : ℝ × ℝ → ℝ := Prod.snd
  have hL := familyAngle_smooth hRe hIm
  have hR := familyAngle_smooth hiRe hiIm
  have hA : Continuous A := hL.continuous.comp (continuous_fst.prodMk hR.continuous)
  have hB : Continuous B := continuous_snd
  have hLift (q : ℝ × ℝ) : Circle.exp (A q) = Circle.exp (B q) := by
    change Circle.exp (familyAngle f (q.1,familyAngle fInv q)) = Circle.exp q.2
    rw [familyAngle_lifts hRe hIm]
    rw [show Circle.exp (familyAngle fInv q) = fInv q.1 (Circle.exp q.2) from
      familyAngle_lifts hiRe hiIm q.1 q.2]
    exact hri q.1 _
  obtain ⟨k,hk⟩ := unique_angle_up_to_deck hA hB hLift (0,0)
  let ψ := fun q => R q-(k:ℝ)*turn
  have hψ : ContDiff ℝ ∞ ψ := hR.sub contDiff_const
  have he (t x : ℝ) : L (t,x+turn)=L (t,x)+turn :=
    familyAngle_degree_one hRe hIm (fun t => (hli t).injective) hp t x
  have hInv (t : ℝ) : RightInverse (fun x => ψ (t,x)) (fun x => L (t,x)) := by
    intro x
    have H := translate_lift_zsmul (a := fun y => L (t,y)) (he t) (-k) (R (t,x))
    push_cast at H
    change L (t,R (t,x)-(k:ℝ)*turn) = x
    have hkx := hk (t,x)
    change L (t,R (t,x)) = x + (k:ℝ)*turn at hkx
    rw [sub_eq_add_neg, ← neg_mul]
    exact H.trans (by linarith)
  have hinj (t : ℝ) : Injective (fun x => L (t,x)) :=
    (strictMono_of_deriv_pos (fun x => by
      rw [(familyAngle_pos_deriv hRe hIm t x).deriv]
      exact hp t x)).injective
  refine ⟨ψ,hψ,fun t x => (hinj t) ?_,hInv⟩
  exact hInv t (L (t,x))

#print axioms unique_angle_up_to_deck
#print axioms familyAngle_smooth_inverse
