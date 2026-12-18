import QuantumDotContinuation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped ComplexConjugate ContDiff ENat
namespace QuantumDotSphere

abbrev R3 : Type := ℝ × ℝ × ℝ

noncomputable def d (z : ℂ) : ℝ := 1+Complex.normSq z

theorem d_pos (z : ℂ) : 0<d z := by unfold d; linarith [Complex.normSq_nonneg z]

noncomputable def num (z : ℂ) : R3 := (2*z.re,2*z.im,1-Complex.normSq z)

noncomputable def sphere (z : ℂ) : R3 :=
  ((num z).1 / d z, (num z).2.1 / d z, (num z).2.2 / d z)

noncomputable def dDiff (z w : ℂ) : ℝ := 2*(z.re*w.re+z.im*w.im)

noncomputable def sphereDiff (z w : ℂ) : R3 :=
  ((2*w.re*d z-2*z.re*dDiff z w)/(d z)^2,
    (2*w.im*d z-2*z.im*dDiff z w)/(d z)^2,
    -2*dDiff z w/(d z)^2)

noncomputable def dot (x y : R3) : ℝ :=
  x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

noncomputable def cross (x y : R3) : R3 :=
  (x.2.1*y.2.2-x.2.2*y.2.1,
    x.2.2*y.1-x.1*y.2.2,
    x.1*y.2.1-x.2.1*y.1)

noncomputable def zPart (dx dy : ℂ) : ℂ := (dx-Complex.I*dy)/2
noncomputable def barPart (dx dy : ℂ) : ℂ := (dx+Complex.I*dy)/2

theorem sphere_unit (z : ℂ) : dot (sphere z) (sphere z)=1 := by
  unfold dot sphere num
  dsimp only
  field_simp [(d_pos z).ne']
  simp only [d,Complex.normSq_apply]
  ring

set_option maxHeartbeats 2000000 in
theorem sphere_energy (z a b : ℂ) :
    dot (sphereDiff z a) (sphereDiff z a) +
    dot (sphereDiff z b) (sphereDiff z b) +
    2*dot (sphere z) (cross (sphereDiff z a) (sphereDiff z b)) =
    16*Complex.normSq (zPart a b)/(d z)^2 := by
  have hd := (d_pos z).ne'
  unfold dot sphere sphereDiff cross num dDiff
  dsimp only
  unfold zPart
  simp only [Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  norm_num
  field_simp [hd]
  simp only [d,Complex.normSq_apply]
  ring

theorem sphere_third (z : ℂ) : (sphere z).2.2=(1-Complex.normSq z)/(1+Complex.normSq z) := rfl

noncomputable def ratio (a b : ℝ) (u v : ℂ) : ℂ := ((Real.sqrt (a/b)):ℂ)*v/conj u

noncomputable def ratioDiff (a b : ℝ) (u v du dv : ℂ) : ℂ :=
  ((Real.sqrt (a/b)):ℂ)*(dv*conj u-v*conj du)/(conj u)^2

theorem sqrt_scale (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Real.sqrt (a/b)*b=Real.sqrt (a*b) := by
  rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  have h := Real.sq_sqrt hb.le
  have hn : Real.sqrt b≠0 := (Real.sqrt_pos.2 hb).ne'
  field_simp
  nlinarith only [h]

theorem ratio_norm_sq (a b : ℝ) (ha : 0<a) (hb : 0<b) (u v : ℂ) :
    Complex.normSq (ratio a b u v) = (a/b)*Complex.normSq v/Complex.normSq u := by
  rw [ratio,Complex.normSq_div,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_conj]
  rw [←pow_two,Real.sq_sqrt (by positivity : 0≤a/b)]

theorem ratio_zPart_from_system (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (u v ux uy vx vy : ℂ) (hu : u≠0)
    (hU : barPart ux uy = (Complex.I*(a:ℂ))*v/2)
    (hV : zPart vx vy = (Complex.I*(b:ℂ))*u/2) :
    zPart (ratioDiff a b u v ux vx) (ratioDiff a b u v uy vy) =
      Complex.I*((Real.sqrt (a*b)):ℂ)/2 * ((d (ratio a b u v):ℝ):ℂ) * (u/conj u) := by
  have hsub :
      zPart (ratioDiff a b u v ux vx) (ratioDiff a b u v uy vy) =
        ((Real.sqrt (a/b)):ℂ) * (zPart vx vy * conj u - v*conj (barPart ux uy)) / (conj u)^2 := by
    unfold zPart ratioDiff barPart
    simp only [map_div₀,map_add,map_mul,Complex.conj_I,Complex.conj_ofNat]
    have hh : conj u ≠ 0 := by simpa using hu
    field_simp
    ring
  rw [hsub,hU,hV]
  simp only [map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofNat]
  have hn : (Complex.normSq u:ℝ)≠0 := by exact (Complex.normSq_pos.2 hu).ne'
  have hnC : ((Complex.normSq u:ℝ):ℂ)≠0 := by exact_mod_cast hn
  have hh : conj u≠0 := by simpa using hu
  unfold d
  rw [ratio_norm_sq a b ha hb u v]
  push_cast
  rw [←show ((Real.sqrt (a/b)):ℂ)*(b:ℂ)=((Real.sqrt (a*b)):ℂ) by exact_mod_cast sqrt_scale a b ha hb,
    ←Complex.mul_conj u,←Complex.mul_conj v]
  have hbC : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  field_simp
  ring

theorem hasDerivAt_ratio {u v : ℝ→ℂ} {du dv : ℂ} {t : ℝ}
    (a b : ℝ) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) (hnz : u t ≠ 0) :
    HasDerivAt (fun s => ratio a b (u s) (v s)) (ratioDiff a b (u t) (v t) du dv) t := by
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu
  have hR := (hv.const_mul ((Real.sqrt (a/b)):ℂ)).div hconj (by simpa using hnz)
  convert hR using 1
  unfold ratioDiff
  change _=(((Real.sqrt (a/b)):ℂ)*dv*conj (u t) -
    ((Real.sqrt (a/b)):ℂ)*v t*conj du)/(conj (u t))^2
  ring

theorem hasDerivAt_sphere {u : ℝ→ℂ} {du : ℂ} {t : ℝ} (hu : HasDerivAt u du t) :
    HasDerivAt (fun s => sphere (u s)) (sphereDiff (u t) du) t := by
  have hx : HasDerivAt (fun s => (u s).re) du.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hy : HasDerivAt (fun s => (u s).im) du.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hN : HasDerivAt (fun s => Complex.normSq (u s)) (dDiff (u t) du) t := by
    convert (hx.mul hx).add (hy.mul hy) using 1
    unfold dDiff
    ring
  have hD := hN.const_add 1
  have hh : (fun s => 1+Complex.normSq (u s)) t≠0 := (d_pos (u t)).ne'
  have hDz := (hx.const_mul 2).div hD hh
  have hDy := (hy.const_mul 2).div hD hh
  have hDx := (hN.const_sub 1).div hD hh
  convert hDz.prodMk (hDy.prodMk hDx) using 1
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · unfold sphereDiff d dDiff
        dsimp only
        ring

theorem ratio_energy_from_system (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (u v ux uy vx vy : ℂ) (hu : u≠0)
    (hU : barPart ux uy = (Complex.I*(a:ℂ))*v/2)
    (hV : zPart vx vy = (Complex.I*(b:ℂ))*u/2) :
    let η := ratio a b u v
    let dx := sphereDiff η (ratioDiff a b u v ux vx)
    let dy := sphereDiff η (ratioDiff a b u v uy vy)
    dot dx dx + dot dy dy + 2*dot (sphere η) (cross dx dy) = 4*a*b := by
  dsimp only
  rw [sphere_energy,ratio_zPart_from_system a b ha hb u v ux uy vx vy hu hU hV]
  simp only [Complex.normSq_mul,Complex.normSq_div,Complex.normSq_I,one_mul,
    Complex.normSq_ofReal,Complex.normSq_conj]
  have h : (Real.sqrt (a*b))^2=a*b := Real.sq_sqrt (by positivity)
  have hh : Complex.normSq u ≠0 := (Complex.normSq_pos.2 hu).ne'
  have hd : d (ratio a b u v)≠0 := (d_pos _).ne'
  rw [div_self hh]
  norm_num [Complex.normSq_natCast]
  field_simp
  nlinarith only [h]

theorem latitude_from_boundary (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (u v : ℂ) (hu : u≠0) (hMIT : Complex.normSq v = Complex.normSq u) :
    (sphere (ratio a b u v)).2.2=(b-a)/(b+a) ∧ -1<(b-a)/(b+a) ∧ (b-a)/(b+a)<1 := by
  have hh := (Complex.normSq_pos.2 hu).ne'
  have hsum : 0 < b+a := by positivity
  refine ⟨?_,(lt_div_iff₀ hsum).2 (by linarith),(div_lt_iff₀ hsum).2 (by linarith)⟩
  rw [sphere_third,ratio_norm_sq a b ha hb u v,hMIT]
  field_simp

noncomputable def J0 (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-1:ℝ)^n*(x^2/4)^n/((n.factorial:ℝ)^2)

noncomputable def J1 (x : ℝ) : ℝ :=
  x/2 * ∑' n : ℕ, (-1:ℝ)^n*(x^2/4)^n/((n.factorial:ℝ)*((n+1).factorial:ℝ))

noncomputable def quotient (x : ℝ) : ℝ := J1 x/J0 x

noncomputable def latitude (a b : ℝ) : ℝ := (b-a)/(b+a)

theorem latitude_quotient (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Real.sqrt ((1-latitude a b)/(1+latitude a b))=a/Real.sqrt (a*b) := by
  have hp : 0< b+a := by positivity
  have hs : 0<Real.sqrt (a*b) := Real.sqrt_pos.2 (by positivity)
  have hnum : (1-latitude a b)/(1+latitude a b)=a/b := by
    unfold latitude
    field_simp [hp.ne',ha.ne',hb.ne']
    ring
  rw [hnum]
  have h := sqrt_scale a b ha hb
  have hn : 0<Real.sqrt (a/b) := Real.sqrt_pos.2 (by positivity)
  have hh : (Real.sqrt (a/b))^2=a/b := Real.sq_sqrt (by positivity)
  rw [eq_div_iff hs.ne',←h]
  have he := (div_mul_cancel₀ a hb.ne')
  rw [←mul_assoc,←pow_two,hh,he]

theorem disk_quotient_from_radial_robin (a k R j : ℝ)
    (hj : k*R ∈ Set.Ioo 0 j) (hJ0 : ∀ x ∈ Set.Ioo 0 j, 0<J0 x)
    (hJder : HasDerivAt J0 (-J1 (k*R)) (k*R))
    (hRobin : deriv (fun r => J0 (k*r)) R+a*J0 (k*R)=0) :
    k*quotient (k*R)=a := by
  have hc : HasDerivAt (fun r : ℝ => k*r) k R := by simpa using (hasDerivAt_id R).const_mul k
  have h := hJder.scomp R hc
  have h' : HasDerivAt (fun r : ℝ => J0 (k*r)) (-J1 (k*R)*k) R := by
    simpa [Function.comp_def,smul_eq_mul,mul_comm] using h
  rw [h'.deriv] at hRobin
  unfold quotient
  rw [←mul_div_assoc, div_eq_iff (hJ0 (k*R) hj).ne']
  linarith

theorem disk_order_and_equality (a k kD R j x : ℝ) (hk : 0<k)
    (hR : 0<R) (hx : x∈ Set.Ioo 0 j) (hd : kD*R∈ Set.Ioo 0 j)
    (hmono : StrictMonoOn quotient (Set.Ioo 0 j))
    (hpos : ∀ y∈Set.Ioo 0 j, 0<quotient y)
    (hGeom : x≤k*R) (hLev : quotient x=a/k) (hDisk : kD*quotient (kD*R)=a) :
    kD≤k ∧ (kD=k → x=k*R) := by
  by_cases hkr : k*R<j
  · have hdom : k*R∈Set.Ioo 0 j := ⟨by positivity,hkr⟩
    have hQ : a≤k*quotient (k*R) := by
      have h := mul_le_mul_of_nonneg_left (hmono.monotoneOn hx hdom hGeom) hk.le
      rw [hLev,mul_div_cancel₀ _ hk.ne'] at h
      exact h
    have hK : kD≤k := by
      by_contra! h
      have hq := hmono hdom hd (mul_lt_mul_of_pos_right h hR)
      have qp := hpos (k*R) hdom
      have hprod := (mul_lt_mul_of_pos_left hq hk).trans_le
        (mul_le_mul_of_nonneg_right h.le (hpos _ hd).le)
      linarith only [hQ,hprod,hDisk]
    refine ⟨hK,?_⟩
    intro hEq
    have hSame : quotient x=quotient (k*R) := by
      rw [hLev, div_eq_iff hk.ne']
      simpa only [←hEq, mul_comm] using hDisk.symm
    exact hmono.injOn hx hdom hSame
  · have h := hd.2.trans_le (le_of_not_gt hkr)
    have hstrict := lt_of_mul_lt_mul_right h hR.le
    exact ⟨hstrict.le, fun he => (hstrict.ne he).elim⟩

def axisX (z : ℂ) (t : ℝ) : ℂ := z+(t:ℂ)
def axisY (z : ℂ) (t : ℝ) : ℂ := z+(t:ℂ)*Complex.I

noncomputable def sphereMap (a b : ℝ) (u v : ℂ→ℂ) (z : ℂ) : R3 :=
  sphere (ratio a b (u z) (v z))

noncomputable def energy (N : ℂ→R3) (z : ℂ) : ℝ :=
  let Nx := deriv (N ∘ axisX z) 0
  let Ny := deriv (N ∘ axisY z) 0
  dot Nx Nx+dot Ny Ny+2*dot (N z) (cross Nx Ny)

theorem physical_sphere_energy (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (u v : ℂ→ℂ) (z ux uy vx vy : ℂ) (hu : u z≠0)
    (hux : HasDerivAt (u ∘ axisX z) ux 0)
    (huy : HasDerivAt (u ∘ axisY z) uy 0)
    (hvx : HasDerivAt (v ∘ axisX z) vx 0)
    (hvy : HasDerivAt (v ∘ axisY z) vy 0)
    (hU : barPart ux uy = (Complex.I*(a:ℂ))*v z/2)
    (hV : zPart vx vy = (Complex.I*(b:ℂ))*u z/2) :
    energy (sphereMap a b u v) z=4*a*b := by
  have hx : axisX z 0=z := by simp [axisX]
  have hy : axisY z 0=z := by simp [axisY]
  have hhx := (hasDerivAt_sphere (hasDerivAt_ratio a b hux hvx
    (by simpa only [Function.comp_apply,hx] using hu))).deriv
  have hhy := (hasDerivAt_sphere (hasDerivAt_ratio a b huy hvy
    (by simpa only [Function.comp_apply,hy] using hu))).deriv
  change deriv (sphereMap a b u v ∘ axisX z) 0 = _ at hhx
  change deriv (sphereMap a b u v ∘ axisY z) 0 = _ at hhy
  simp only [Function.comp_apply,hx] at hhx
  simp only [Function.comp_apply,hy] at hhy
  unfold energy
  dsimp only
  rw [hhx,hhy]
  exact ratio_energy_from_system a b ha hb (u z) (v z) ux uy vx vy hu hU hV

noncomputable def azimuth (N : R3) : ℂ := (N.1:ℂ)+((N.2.1:ℝ):ℂ)*Complex.I

theorem azimuth_of_sphere (z : ℂ) : azimuth (sphere z) = ((2/d z:ℝ):ℂ)*z := by
  apply Complex.ext <;> simp [azimuth,sphere,num,Complex.mul_re,Complex.mul_im] <;> ring

structure WindingRules (K : Type*) (winding : (K→ℂ)→ℤ) : Prop where
  mul {f g : K→ℂ} : (∀ x, f x≠0) → (∀ x, g x≠0) →
    winding (fun x => f x*g x)=winding f+winding g
  invConj {f : K→ℂ} : (∀ x, f x≠0) → winding (fun x => (conj (f x))⁻¹)=winding f
  positive {f : K→ℝ} : (∀ x, 0<f x) → winding (fun x => (f x:ℂ))=0
  imag : winding (fun _ => Complex.I)=0

theorem boundary_azimuth_winding {K : Type*} (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (u v ν : K→ℂ) (hu : ∀ z, u z≠0) (hn : ∀ z, ‖ν z‖=1)
    (hMIT : ∀ z, v z=Complex.I*ν z*u z)
    (winding : (K→ℂ)→ℤ) (rules : WindingRules K winding)
    (hU : winding u=0) (hN : winding ν=1) :
    winding (fun z => azimuth (sphere (ratio a b (u z) (v z))))=1 := by
  let fac (z : K) := 2/d (ratio a b (u z) (v z)) * Real.sqrt (a/b)
  have hf (z : K) : 0<fac z := by
    dsimp [fac]
    exact mul_pos (div_pos (by norm_num) (d_pos _)) (Real.sqrt_pos.2 (by positivity))
  have hn' (z : K) : ν z≠0 := norm_pos_iff.mp (by rw [hn]; norm_num)
  have hi : Complex.I≠0 := Complex.I_ne_zero
  have hj (z : K) : (conj (u z))⁻¹≠0 := inv_ne_zero (by simpa using hu z)
  have hfac (z : K) : (fac z:ℂ)≠0 := by exact_mod_cast (hf z).ne'
  have he (z : K) : azimuth (sphere (ratio a b (u z) (v z))) =
      (fac z:ℂ)*((Complex.I*ν z)*(u z*(conj (u z))⁻¹)) := by
    rw [azimuth_of_sphere]
    simp only [fac,Complex.ofReal_mul]
    generalize ((2 / d (ratio a b (u z) (v z)):ℝ):ℂ) = c
    rw [ratio,hMIT z,div_eq_mul_inv]
    ring
  simp_rw [he]
  rw [rules.mul (f:=fun z => (fac z:ℂ)) hfac (fun z => mul_ne_zero (mul_ne_zero hi (hn' z)) (mul_ne_zero (hu z) (hj z))),
    rules.positive hf]
  rw [rules.mul (f:=fun z => Complex.I*ν z) (fun z => mul_ne_zero hi (hn' z)) (fun z => mul_ne_zero (hu z) (hj z))]
  rw [rules.mul (f:=fun _ => Complex.I) (fun _ => hi) hn',
    rules.imag,hN,rules.mul hu hj,rules.invConj hu,hU]
  norm_num

theorem normSq_mit (u v ν : ℂ) (hn : ‖ν‖=1) (hMIT : v=Complex.I*ν*u) :
    Complex.normSq v=Complex.normSq u := by
  rw [hMIT,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_I,Complex.normSq_eq_norm_sq,hn]
  norm_num

def IsDisk (Ω : Set ℂ) : Prop := ∃ (c : ℂ) (r : ℝ), 0<r ∧ Ω=Metric.ball c r

structure ModeSystem (Ω : Set ℂ) (a b : ℝ) (u v : ℂ→ℂ)
    (ν : frontier Ω → ℂ) : Prop where
  nonzero : ∀ z ∈ closure Ω, u z≠0
  MIT : ∀ z : frontier Ω, v z.val=Complex.I*ν z*u z.val
  unit_normal : ∀ z, ‖ν z‖=1
  smooth_u : ContDiffOn ℝ ∞ u (closure Ω)
  smooth_v : ContDiffOn ℝ ∞ v (closure Ω)
  analytic_u : ContDiffOn ℝ ω u Ω
  analytic_v : ContDiffOn ℝ ω v Ω
  interior : ∀ z∈Ω, ∃ ux uy vx vy : ℂ,
    HasDerivAt (u ∘ axisX z) ux 0 ∧
    HasDerivAt (u ∘ axisY z) uy 0 ∧
    HasDerivAt (v ∘ axisX z) vx 0 ∧
    HasDerivAt (v ∘ axisY z) vy 0 ∧
    barPart ux uy = (Complex.I*(a:ℂ))*v z/2 ∧
    zPart vx vy = (Complex.I*(b:ℂ))*u z/2

theorem sphere_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n sphere := by
  have hx : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  have hh : ContDiff ℝ n Complex.normSq := by
    convert (hx.mul hx).add (hy.mul hy) using 1
  have hd : ContDiff ℝ n d := by unfold d; fun_prop
  have hn1 : ContDiff ℝ n (fun z : ℂ => 2*z.re) := by fun_prop
  have hn2 : ContDiff ℝ n (fun z : ℂ => 2*z.im) := by fun_prop
  have hn3 : ContDiff ℝ n (fun z : ℂ => 1-Complex.normSq z) := by fun_prop
  exact (hn1.div hd (fun z => (d_pos z).ne')).prodMk
    ((hn2.div hd (fun z => (d_pos z).ne')).prodMk (hn3.div hd (fun z => (d_pos z).ne')))

theorem sphereMap_contDiffOn {n : WithTop ℕ∞} (a b : ℝ) (u v : ℂ→ℂ) (S : Set ℂ)
    (hu : ContDiffOn ℝ n u S) (hv : ContDiffOn ℝ n v S) (hn : ∀ z∈S, u z≠0) :
    ContDiffOn ℝ n (sphereMap a b u v) S := by
  have hd : ContDiffOn ℝ n (fun z => conj (u z)) S :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hu)
  have hc : ContDiffOn ℝ n (fun z => ((Real.sqrt (a/b)):ℂ)*v z) S :=
    contDiffOn_const.mul hv
  have hi : ContDiffOn ℝ n (fun z => (conj (u z))⁻¹) S := by
    intro z hz
    exact (hd z hz).inv (by simpa using hn z hz)
  simpa [sphereMap,ratio,div_eq_mul_inv,Function.comp_def] using
    (sphere_contDiff.comp_contDiffOn (hc.mul hi))

def WindingDegreeBridge (Ω : Set ℂ) (winding : (frontier Ω→ℂ)→ℤ)
    (regular : (ℂ→R3)→R3→Prop) (degree : (ℂ→R3)→R3→ℤ) : Prop :=
  ∀ (N : ℂ→R3) (c : ℝ), -1<c → c<1 → ContDiffOn ℝ ∞ N (closure Ω) →
    (∀ z∈closure Ω, dot (N z) (N z)=1 ∧ -1<(N z).2.2) →
    (∀ z : frontier Ω, (N z.val).2.2=c) →
    winding (fun z : frontier Ω => azimuth (N z.val))=1 →
    ∀ y, regular N y → c<y.2.2 → degree N y=1

def GeometricComparison (Ω : Set ℂ) (R j : ℝ)
    (regular : (ℂ→R3)→R3→Prop) (degree : (ℂ→R3)→R3→ℤ) : Prop :=
  ∀ (N : ℂ→R3) (k c : ℝ), 0<k → -1<c → c<1 →
    ContDiffOn ℝ ∞ N (closure Ω) → ContDiffOn ℝ ω N Ω →
    (∀ z∈closure Ω, dot (N z) (N z)=1) →
    (∀ z∈Ω, energy N z=4*k^2) →
    (∀ z : frontier Ω, (N z.val).2.2=c) →
    (∀ y, regular N y → c<y.2.2 → degree N y=1) →
    ∃ x : ℝ, x∈ Set.Ioo 0 j ∧ quotient x = Real.sqrt ((1-c)/(1+c)) ∧
      x≤k*R ∧ (x=k*R → IsDisk Ω)

theorem smooth_domain_comparison_from_actual_mode (Ω : Set ℂ) (a b kD R j : ℝ)
    (ha : 0<a) (hb : 0<b) (hkD : 0<kD) (hR : 0<R)
    (u v : ℂ→ℂ) (ν : frontier Ω → ℂ) (mode : ModeSystem Ω a b u v ν)
    (winding : (frontier Ω→ℂ)→ℤ) (rules : WindingRules (frontier Ω) winding)
    (hU : winding (fun z : frontier Ω => u z.val)=0) (hN : winding ν=1)
    (regular : (ℂ→R3)→R3→Prop) (degree : (ℂ→R3)→R3→ℤ)
    (degreeBridge : WindingDegreeBridge Ω winding regular degree)
    (geo : GeometricComparison Ω R j regular degree)
    (hd : kD*R ∈ Set.Ioo 0 j)
    (hquot : StrictMonoOn quotient (Set.Ioo 0 j))
    (hquotp : ∀ y ∈ Set.Ioo 0 j, 0<quotient y)
    (hJ0 : ∀ y ∈ Set.Ioo 0 j, 0<J0 y)
    (hJder : HasDerivAt J0 (-J1 (kD*R)) (kD*R))
    (hRobin : deriv (fun r => J0 (kD*r)) R+a*J0 (kD*R)=0) :
    kD^2≤a*b ∧ (kD^2=a*b → IsDisk Ω) := by
  let k := Real.sqrt (a*b)
  have hk : 0<k := Real.sqrt_pos.2 (by positivity)
  have hk2 : k^2=a*b := Real.sq_sqrt (by positivity)
  let N := sphereMap a b u v
  have hunit (z : ℂ) : dot (N z) (N z)=1 := sphere_unit _
  have he (z : ℂ) (hz : z∈Ω) : energy N z=4*k^2 := by
    obtain ⟨ux,uy,vx,vy,hux,huy,hvx,hvy,hU1,hV1⟩ := mode.interior z hz
    rw [hk2,←mul_assoc]
    exact physical_sphere_energy a b ha hb u v z ux uy vx vy (mode.nonzero z (subset_closure hz))
      hux huy hvx hvy hU1 hV1
  have hu (z : frontier Ω) : u z.val≠0 := mode.nonzero _ z.prop.1
  have hLat := latitude_from_boundary a b ha hb
  have hbLat (z : frontier Ω) : (N z.val).2.2=latitude a b :=
    (hLat (u z.val) (v z.val) (hu z) (normSq_mit _ _ _ (mode.unit_normal z) (mode.MIT z))).1
  have hBounds : -1<latitude a b ∧ latitude a b<1 := by
    have hsum : 0<b+a := by positivity
    exact ⟨(lt_div_iff₀ hsum).2 (by linarith),(div_lt_iff₀ hsum).2 (by linarith)⟩
  have hw : winding (fun z : frontier Ω => azimuth (N z.val))=1 :=
    boundary_azimuth_winding a b ha hb _ _ ν hu mode.unit_normal mode.MIT winding rules hU hN
  have hsmooth := sphereMap_contDiffOn a b u v (closure Ω) mode.smooth_u mode.smooth_v mode.nonzero
  have hsouth (z : ℂ) : -1<(N z).2.2 := by
    change -1<(sphere (ratio a b (u z) (v z))).2.2
    rw [sphere_third]
    have hh := d_pos (ratio a b (u z) (v z))
    unfold d at hh
    apply (lt_div_iff₀ hh).2
    linarith
  have hdegree := degreeBridge N (latitude a b) hBounds.1 hBounds.2 hsmooth
    (fun z _ => ⟨hunit z,hsouth z⟩) hbLat hw
  obtain ⟨x,hx,hq,hxle,hEq⟩ := geo N k (latitude a b) hk hBounds.1 hBounds.2 hsmooth
    (sphereMap_contDiffOn a b u v Ω mode.analytic_u mode.analytic_v
      (fun z hz => mode.nonzero z (subset_closure hz))) (fun z _ => hunit z) he hbLat hdegree
  rw [latitude_quotient a b ha hb] at hq
  have hs' := disk_order_and_equality a k kD R j x hk hR hx hd hquot hquotp hxle hq
    (disk_quotient_from_radial_robin a kD R j hd hJ0 hJder hRobin)
  refine ⟨(pow_le_pow_left₀ hkD.le hs'.1 2).trans_eq hk2,?_⟩
  intro heq
  have hroot : kD=k := by
    by_contra h
    have hstrict := lt_of_le_of_ne hs'.1 h
    have hsq := pow_lt_pow_left₀ hstrict hkD.le (by decide : 2≠0)
    linarith only [hsq,heq,hk2]
  exact hEq (hs'.2 hroot)

noncomputable def extOnClosure (Ω : Set ℂ) (f : C(closure Ω,ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if h : z∈closure Ω then f ⟨z,h⟩ else 0

theorem extOnClosure_matches (Ω : Set ℂ) (f : C(closure Ω,ℂ)) (z : closure Ω) :
    extOnClosure Ω f z.val=f z := by
  classical
  unfold extOnClosure
  simp [z.prop]

def smoothDiskSpectralInput (a R j μD : ℝ) : Prop :=
    0<μD ∧
    Real.sqrt μD*R ∈ Set.Ioo 0 j ∧
    HasDerivAt J0 (-J1 (Real.sqrt μD*R)) (Real.sqrt μD*R) ∧
    deriv (fun r => J0 (Real.sqrt μD*r)) R+a*J0 (Real.sqrt μD*R)=0

noncomputable def radius (Ω : Set ℂ) : ℝ :=
  Real.sqrt ((MeasureTheory.volume.real Ω)/Real.pi)

theorem smooth_scalar_faber_krahn_comparison (Ω : Set ℂ)
    (hBound : Bornology.IsBounded Ω) (hNonempty : Ω.Nonempty)
    (positiveArea : 0<MeasureTheory.volume.real Ω)
    (bottom : ℝ→ℝ) (mode : ℝ→QuantumDotContinuation.Ground (closure Ω)→Prop)
    (continuation : QuantumDotContinuation.PlanarContinuation Ω hBound hNonempty bottom mode)
    (a μD j : ℝ) (ha : 0<a)
    (disk : smoothDiskSpectralInput a (radius Ω) j μD)
    (hquot : StrictMonoOn quotient (Set.Ioo 0 j))
    (hquotp : ∀ y ∈ Set.Ioo 0 j, 0<quotient y)
    (hJ0 : ∀ y ∈ Set.Ioo 0 j, 0<J0 y)
    (ν : frontier Ω → ℂ)
    (winding : (frontier Ω→ℂ)→ℤ) (rules : WindingRules (frontier Ω) winding)
    (normal_turn : winding ν=1)
    (regular : (ℂ→R3)→R3→Prop) (degree : (ℂ→R3)→R3→ℤ)
    (degreeBridge : WindingDegreeBridge Ω winding regular degree)
    (geom : GeometricComparison Ω (radius Ω) j regular degree)
    (physicalSystem : ∀ g : QuantumDotContinuation.Ground (closure Ω),
      mode a g → QuantumDotContinuation.Good g →
      ModeSystem Ω a (bottom a/a) (extOnClosure Ω g.u) (extOnClosure Ω g.v) ν)
    (extends_winding_zero : ∀ g : QuantumDotContinuation.Ground (closure Ω),
      mode a g → QuantumDotContinuation.Good g →
      winding (fun z : frontier Ω => extOnClosure Ω g.u z.val)=0) :
    μD≤bottom a ∧ (μD=bottom a → IsDisk Ω) := by
  obtain ⟨g,hm,hgood,_⟩ := QuantumDotContinuation.planar_scalar_nonvanishing_and_simplicity
    Ω hBound hNonempty bottom mode continuation a ha
  let a' : QuantumDotContinuation.Positive := ⟨a,ha⟩
  letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hBound.isCompact_closure
  letI : Nonempty (closure Ω) := nonempty_subtype.mpr (hNonempty.mono subset_closure)
  have C : QuantumDotContinuation.ClassicalContinuation (MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume)
      (Subtype.val ⁻¹' frontier Ω) (fun p : QuantumDotContinuation.Positive => bottom p.val/p.val) mode :=
    continuation
  have hb : 0<bottom a/a := C.positiveCoef a'
  have hR : 0<radius Ω := Real.sqrt_pos.2 (div_pos positiveArea Real.pi_pos)
  obtain ⟨hD0,hDr,hDj,hDb⟩ := disk
  have hkD := Real.sqrt_pos.2 hD0
  have result := smooth_domain_comparison_from_actual_mode Ω a (bottom a/a) (Real.sqrt μD) (radius Ω) j
    ha hb hkD hR (extOnClosure Ω g.u) (extOnClosure Ω g.v) ν (physicalSystem g hm hgood)
    winding rules (extends_winding_zero g hm hgood) normal_turn regular degree degreeBridge geom hDr hquot hquotp hJ0 hDj hDb
  have he : a*(bottom a/a)=bottom a := by field_simp
  rwa [Real.sq_sqrt hD0.le,he] at result

end QuantumDotSphere

