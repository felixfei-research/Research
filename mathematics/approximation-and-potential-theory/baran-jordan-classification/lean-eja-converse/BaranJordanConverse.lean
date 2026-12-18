import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open scoped RealInnerProductSpace
noncomputable section
namespace BaranJordan

theorem unit_unitAngle (c s : ℝ) (h : c^2+s^2=1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  let w : ℂ := ⟨c,s⟩
  have hw : ‖w‖=1 := by
    rw [Complex.norm_def]
    change Real.sqrt (c*c+s*s) = 1
    rw [← pow_two,← pow_two,h]
    simp
  have hn : w ≠ 0 := by intro hh; rw [hh,norm_zero] at hw; norm_num at hw
  exact ⟨Complex.arg w,by simpa [hw,w] using Complex.cos_arg hn,
    by simpa [hw,w] using Complex.sin_arg w⟩

theorem scalar_angle_test (b lam q : ℝ)
    (h : ∀ θ : ℝ, 0 ≤ (Real.cos (θ/2))^2*b+Real.sin θ*(lam*b)+(Real.sin (θ/2))^2*q) :
    lam^2*b ≤ q := by
  let R := Real.sqrt (1+lam^2)
  have hr : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR : R^2 = 1+lam^2 := Real.sq_sqrt (by positivity)
  let c := lam/R
  let s := -1/R
  have hcs : c^2+s^2=1 := by
    unfold c s
    rw [div_pow,div_pow,← add_div,hR]
    rw [neg_one_pow_two, add_comm (lam^2) 1, div_self (by positivity : 1+lam^2 ≠ 0)]
  obtain ⟨θ,hc,hs⟩ := unit_unitAngle c s hcs
  have hh := h (2*θ)
  rw [mul_div_cancel_left₀ θ two_ne_zero,Real.sin_two_mul,hc,hs] at hh
  have h0 : R^2 * (c^2*b+2*s*c*(lam*b)+s^2*q) = q-lam^2*b := by
    unfold c s
    field_simp [hr.ne']
    ring
  exact sub_nonneg.mp (h0 ▸ mul_nonneg (sq_nonneg R) hh)


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure JordanData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  mul : E →ₗ[ℝ] E →ₗ[ℝ] E
  unit : E
  comm : ∀ x y, mul x y = mul y x
  left_unit : ∀ x, mul unit x = x
  invariant : ∀ x y z, ⟪mul x y,z⟫ = ⟪y,mul x z⟫
  jordan : ∀ x y, mul (mul x x) (mul x y) = mul x (mul (mul x x) y)

namespace JordanData

variable (J : JordanData E)
local infixl:72 " ◇ " => J.mul
def cone (x : E) : Prop := ∃ z, z ◇ z = x
def τ (x : E) : ℝ := ⟪J.unit,x⟫
def base (x : E) : Prop := J.cone x ∧ J.τ x = 1
def P (a x : E) : E := (2:ℝ) • (a ◇ (a ◇ x)) - (a ◇ a) ◇ x
def angular (ρ v : E) : Prop := ∃ q, J.base q ∧ ∀ θ : ℝ, J.base
  ((Real.cos (θ/2))^2 • ρ + Real.sin θ • v + (Real.sin (θ/2))^2 • q)

theorem right_unit (x : E) : x ◇ J.unit = x := by rw [J.comm,J.left_unit]
theorem quadratic_rep_expansion (a ρ : E) (c s : ℝ) :
    J.P (c • J.unit+s • a) ρ =
      c^2 • ρ+(2*c*s) • (a ◇ ρ)+s^2 • J.P a ρ := by
  simp only [P, map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    J.left_unit,right_unit,smul_add,smul_sub,smul_smul]
  module

theorem quadratic_rep_trace (a ρ : E) : J.τ (J.P a ρ) = ⟪ρ,a ◇ a⟫ := by
  have h₁ : ⟪J.unit,a ◇ (a ◇ ρ)⟫ = ⟪ρ,a ◇ a⟫ := by
    rw [← J.invariant a J.unit (a ◇ ρ),right_unit,
      ← J.invariant a a ρ,real_inner_comm]
  have h₂ : ⟪J.unit,(a ◇ a) ◇ ρ⟫ = ⟪ρ,a ◇ a⟫ := by
    rw [← J.invariant (a ◇ a) J.unit ρ,right_unit,real_inner_comm]
  rw [τ,P,inner_sub_right,real_inner_smul_right,h₁,h₂]
  ring

theorem energy_eq (a ρ : E) : ⟪ρ ◇ a,a⟫ = ⟪ρ,a ◇ a⟫ := by
  rw [J.comm ρ a,J.invariant]

theorem trace_angular_of_energy_one (ρ v a : E) (hρ : J.base ρ) (hv : J.τ v = 0)
    (he : ρ ◇ a = v) (hE : ⟪v,a⟫ = 1)
    (quadratic_positive : ∀ a x, J.cone x → J.cone (J.P a x)) : J.angular ρ v := by
  have hq : J.τ (J.P a ρ) = 1 := by rw [quadratic_rep_trace,← energy_eq,he,hE]
  refine ⟨J.P a ρ,⟨quadratic_positive a ρ hρ.1,hq⟩,?_⟩
  intro θ
  constructor
  · have hh := quadratic_positive (Real.cos (θ/2) • J.unit + Real.sin (θ/2) • a) ρ hρ.1
    rw [quadratic_rep_expansion,J.comm a ρ,he,show (2*Real.cos (θ/2)*Real.sin (θ/2)) = 2*Real.sin (θ/2)*Real.cos (θ/2) by ring,
      ← Real.sin_two_mul,show 2*(θ/2)=θ by ring] at hh
    exact hh
  · simp only [τ,inner_add_right,real_inner_smul_right]
    change Real.cos (θ/2)^2 * J.τ ρ + Real.sin θ * J.τ v + Real.sin (θ/2)^2 * J.τ (J.P a ρ)=1
    rw [hρ.2,hv,hq,mul_one,mul_zero,add_zero,mul_one,add_comm,Real.sin_sq_add_cos_sq]


def Spectrum (a : E) (m : ℕ) (e : Fin m → E) (lam : Fin m → ℝ) : Prop :=
  (∑ i, e i) = J.unit ∧ (∑ i, lam i • e i) = a ∧
  (∀ i, e i ◇ e i = e i) ∧ (∀ i j, i ≠ j → e i ◇ e j = 0) ∧ (∀ i, e i ≠ 0)
theorem effect_eigen {a : E} {m : ℕ} {e : Fin m → E} {lam : Fin m → ℝ}
    (hs : J.Spectrum a m e lam) (i : Fin m) : a ◇ e i = lam i • e i := by
  conv_lhs => rw [← hs.2.1]
  simp only [map_sum,LinearMap.sum_apply,LinearMap.map_smul,LinearMap.smul_apply]
  rw [Finset.sum_eq_single i]
  · rw [hs.2.2.1 i]
  · intro j _ hj; rw [hs.2.2.2.1 j i hj,smul_zero]
  · simp

theorem frame_scores {a ρ v : E} {m : ℕ} {e : Fin m → E} {lam : Fin m → ℝ}
    (hs : J.Spectrum a m e lam) (he : ρ ◇ a=v) :
    (∀ i, J.cone (e i) ∧ ⟪e i,v⟫ = lam i * ⟪e i,ρ⟫) ∧
    ⟪v,a⟫ = ∑ i, lam i^2 * ⟪e i,ρ⟫ := by
  have hr (i : Fin m) : ⟪e i,v⟫ = lam i * ⟪e i,ρ⟫ := by
    rw [← he,J.comm ρ a,← J.invariant, J.effect_eigen hs,real_inner_smul_left]
  refine ⟨fun i => ⟨⟨e i,hs.2.2.1 i⟩, hr i⟩,?_⟩
  rw [← hs.2.1,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right]
  calc
    _ = lam i * ⟪e i,v⟫ := congrArg (fun x : ℝ => lam i * x) (real_inner_comm _ _)
    _ = _ := by rw [hr]; ring

theorem energy_le_of_angular {ρ v a : E} {m : ℕ} {e : Fin m → E} {lam : Fin m → ℝ}
    (hs : J.Spectrum a m e lam) (he : ρ ◇ a=v) (hA : J.angular ρ v)
    (positive_pair : ∀ x y, J.cone x → J.cone y → 0 ≤ ⟪x,y⟫) : ⟪v,a⟫ ≤ 1 := by
  obtain ⟨q,hq,harc⟩ := hA
  obtain ⟨hf,hE⟩ := J.frame_scores hs he
  have hx (i : Fin m) : lam i^2 * ⟪e i,ρ⟫ ≤ ⟪e i,q⟫ := by
    apply scalar_angle_test
    intro θ
    have hy := positive_pair (e i) _ (hf i).1 (harc θ).1
    simpa only [inner_add_right,real_inner_smul_right,(hf i).2] using hy
  rw [hE, ← hq.2, τ, ← hs.1, sum_inner]
  exact Finset.sum_le_sum fun i _ => hx i


theorem jordan_converse_Eq2 [FiniteDimensional ℝ E]
    (ρ v : E) (hρ : J.base ρ) (hv : J.τ v = 0)
    (peircePositive : ∀ x ≠ 0, 0 < ⟪ρ ◇ x,x⟫)
    (spectralJordan : ∀ a : E, ∃ (m : ℕ) (e : Fin m → E) (lam : Fin m → ℝ), J.Spectrum a m e lam)
    (selfDualPositive : ∀ x y, J.cone x → J.cone y → 0 ≤ ⟪x,y⟫)
    (quadraticPositive : ∀ a x, J.cone x → J.cone (J.P a x))
    (δ : E → ℝ) (δpos : 0 ≤ δ v)
    (δhom : ∀ t : ℝ, 0 < t → δ (t • v) = t*δ v)
    (angular_BLMR : ∀ t : ℝ, 0 < t → (δ (t • v) ≤ 1 ↔ J.angular ρ (t • v))) :
    ∃ a : E, ρ ◇ a = v ∧ (∀ b, ρ ◇ b = v → b=a) ∧ δ v^2 = ⟪v,a⟫ ∧
      ∃ (m : ℕ) (e : Fin m → E) (lam : Fin m → ℝ),
        J.Spectrum a m e lam ∧ (∀ i, 0 < ⟪e i,ρ⟫) ∧
        (∑ i, ⟪e i,v⟫ ^ 2 / ⟪e i,ρ⟫) = δ v^2 := by
  have hin : Function.Injective (J.mul ρ) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    by_contra h
    have hp := peircePositive z h
    simp [hz] at hp
  obtain ⟨a,he⟩ := LinearMap.injective_iff_surjective.mp hin v
  obtain ⟨m,e,lam,hs⟩ := spectralJordan a
  have hp (i : Fin m) : 0 < ⟪e i,ρ⟫ := by
    have h := peircePositive (e i) (hs.2.2.2.2 i)
    rwa [J.comm ρ (e i),J.invariant,hs.2.2.1 i,real_inner_comm] at h
  let E0 := ⟪v,a⟫
  have hE0 : 0 ≤ E0 := by
    by_cases h : a=0
    · simp [E0,h]
    · dsimp [E0]
      rw [← he]
      exact (peircePositive a h).le
  let C := Real.sqrt E0
  have hC2 : C^2 = E0 := Real.sq_sqrt hE0
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hscale (t : ℝ) : ⟪t • v,t • a⟫=t^2*E0 := by
    rw [real_inner_smul_left,real_inner_smul_right]
    dsimp [E0]
    ring
  have hbound (t : ℝ) (ht : 0<t) (h : t*δ v ≤ 1) : (t*C)^2 ≤ 1 := by
    have hAng : J.angular ρ (t • v) := (angular_BLMR t ht).1 ((δhom t ht).symm ▸ h)
    obtain ⟨mt,et,lt,htspec⟩ := spectralJordan (t • a)
    have htE := J.energy_le_of_angular htspec (by rw [map_smul,he]) hAng selfDualPositive
    rw [hscale,← hC2,← mul_pow] at htE
    exact htE
  have hLower : C ≤ δ v := by
    by_contra! h
    let b := (C+δ v)/2
    have hb : 0 < b := by dsimp [b]; linarith
    have hh : (1/b)*δ v ≤ 1 := by
      rw [one_div,inv_mul_eq_div]
      exact (div_le_one hb).2 (by dsimp [b]; linarith)
    have hh' := hbound (1/b) (one_div_pos.mpr hb) hh
    have hbig : 1 < (1/b)*C := by
      rw [one_div,inv_mul_eq_div]
      exact (lt_div_iff₀ hb).2 (by dsimp [b]; linarith)
    nlinarith
  have hUpper : δ v ≤ C := by
    rcases hC0.eq_or_lt with hC|hC
    · have hEzero : E0=0 := by rw [← hC2,← hC,zero_pow two_ne_zero]
      have ha : a=0 := by
        by_contra hz
        have h := peircePositive a hz
        rw [he,show ⟪v,a⟫ = E0 from rfl,hEzero] at h
        exact lt_irrefl 0 h
      have hz : v=0 := by rw [← he,ha,map_zero]
      have hh := δhom 2 (by norm_num)
      rw [hz,smul_zero] at hh
      rw [hz,← hC]
      linarith
    · let t := 1/C
      have ht : 0 < t := one_div_pos.mpr hC
      have hh : t*C=1 := one_div_mul_cancel (ne_of_gt hC)
      have hve : J.τ (t • v) = 0 := by simp [τ,real_inner_smul_right,show ⟪J.unit,v⟫=0 from hv]
      have hV : ρ ◇ (t • a) = t • v := by rw [map_smul,he]
      have hq : ⟪t • v,t • a⟫ = 1 := by rw [hscale,← hC2,← mul_pow,hh,one_pow]
      have hang := J.trace_angular_of_energy_one ρ (t • v) (t • a) hρ hve hV hq quadraticPositive
      have hδ := (angular_BLMR t ht).2 hang
      rw [δhom t ht] at hδ
      exact le_of_mul_le_mul_left (hδ.trans_eq hh.symm) ht
  have hM : δ v^2 = E0 := by rw [le_antisymm hUpper hLower,hC2]
  obtain ⟨hf,hE⟩ := J.frame_scores hs he
  refine ⟨a,he,fun b hb => hin (hb.trans he.symm),hM,m,e,lam,hs,hp,?_⟩
  rw [hM,show E0=⟪v,a⟫ from rfl,hE]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hf i).2]
  field_simp [(hp i).ne']



theorem nonzero_effect_positive (ρ u : E) (hu : J.cone u) (hn : u ≠ 0)
    (hp : ∀ x ≠ 0, 0 < ⟪ρ ◇ x,x⟫) : 0 < ⟪u,ρ⟫ := by
  obtain ⟨a,ha⟩ := hu
  have hz : a ≠ 0 := by
    intro h
    apply hn
    rw [← ha,h,map_zero]
  have h := hp a hz
  rwa [J.comm ρ a,J.invariant,ha,real_inner_comm] at h

theorem arbitrary_measurement_bound
    (ρ v : E) (m : ℕ) (u : Fin m → E)
    (hu : ∀ i, J.cone (u i) ∧ u i ≠ 0) (hs : ∑ i, u i = J.unit)
    (hp : ∀ x ≠ 0, 0 < ⟪ρ ◇ x,x⟫)
    (positivePair : ∀ x y, J.cone x → J.cone y → 0 ≤ ⟪x,y⟫)
    (hAng : J.angular ρ v) :
    (∑ i, ⟪u i,v⟫^2 / ⟪u i,ρ⟫) ≤ 1 := by
  obtain ⟨q,hq,ha⟩ := hAng
  have hh (i : Fin m) : ⟪u i,v⟫^2 / ⟪u i,ρ⟫ ≤ ⟪u i,q⟫ := by
    have hpos := J.nonzero_effect_positive ρ (u i) (hu i).1 (hu i).2 hp
    have h := scalar_angle_test ⟪u i,ρ⟫ (⟪u i,v⟫/⟪u i,ρ⟫) ⟪u i,q⟫
      (fun θ => by
        have hθ := positivePair (u i) _ (hu i).1 (ha θ).1
        simpa only [inner_add_right,real_inner_smul_right,div_mul_cancel₀ _ hpos.ne'] using hθ)
    convert h using 1
    field_simp [hpos.ne']
  calc
    _ ≤ ∑ i, ⟪u i,q⟫ := Finset.sum_le_sum fun i _ => hh i
    _ = 1 := by rw [← sum_inner,hs,← show J.τ q = ⟪J.unit,q⟫ from rfl,hq.2]

theorem all_measurements_optimal_Eq2 [FiniteDimensional ℝ E]
    (ρ v : E) (hρ : J.base ρ) (hv : J.τ v = 0)
    (peircePositive : ∀ x ≠ 0, 0 < ⟪ρ ◇ x,x⟫)
    (spectralJordan : ∀ a : E, ∃ (m : ℕ) (e : Fin m → E) (lam : Fin m → ℝ), J.Spectrum a m e lam)
    (selfDualPositive : ∀ x y, J.cone x → J.cone y → 0 ≤ ⟪x,y⟫)
    (quadraticPositive : ∀ a x, J.cone x → J.cone (J.P a x))
    (δ : E → ℝ) (δpos : 0 ≤ δ v)
    (δhom : ∀ t : ℝ, 0 < t → δ (t • v) = t*δ v)
    (angular_BLMR : ∀ t : ℝ, 0 < t → (δ (t • v) ≤ 1 ↔ J.angular ρ (t • v))) :
    ∃ a : E, ρ ◇ a = v ∧ (∀ b, ρ ◇ b = v → b=a) ∧ δ v^2 = ⟪v,a⟫ ∧
      (∀ (m : ℕ) (u : Fin m → E), (∀ i, J.cone (u i) ∧ u i ≠ 0) →
        (∑ i, u i = J.unit) → (∑ i, ⟪u i,v⟫^2 / ⟪u i,ρ⟫) ≤ δ v^2) ∧
      ∃ (m : ℕ) (e : Fin m → E) (lam : Fin m → ℝ),
        J.Spectrum a m e lam ∧ (∀ i, 0 < ⟪e i,ρ⟫) ∧
        (∑ i, ⟪e i,v⟫ ^ 2 / ⟪e i,ρ⟫) = δ v^2 := by
  obtain ⟨a,he,hu,hE,hatt⟩ := J.jordan_converse_Eq2 ρ v hρ hv peircePositive spectralJordan
    selfDualPositive quadraticPositive δ δpos δhom angular_BLMR
  refine ⟨a,he,hu,hE,?_,hatt⟩
  intro m u huc hsum
  rcases δpos.eq_or_lt with hz | hz
  · have hEq : ⟪v,a⟫ = 0 := by rw [← hE,← hz,zero_pow two_ne_zero]
    have ha : a = 0 := by
      by_contra hn
      have h := peircePositive a hn
      rw [he,hEq] at h
      exact lt_irrefl _ h
    have hV : v=0 := by rw [← he,ha,map_zero]
    simpa only [hV,inner_zero_right,zero_pow two_ne_zero,zero_div,Finset.sum_const_zero] using sq_nonneg (δ (0:E))
  · let t := 1/δ v
    have ht : 0 < t := one_div_pos.mpr hz
    have htt : t * δ v = 1 := one_div_mul_cancel hz.ne'
    have hang : J.angular ρ (t • v) := (angular_BLMR t ht).1 (by rw [δhom t ht,htt])
    have hh := J.arbitrary_measurement_bound ρ (t • v) m u huc hsum peircePositive selfDualPositive hang
    have hscale : (∑ i, ⟪u i,t • v⟫^2 / ⟪u i,ρ⟫) =
        t^2 * (∑ i, ⟪u i,v⟫^2 / ⟪u i,ρ⟫) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right,mul_pow,mul_div_assoc]
    rw [hscale] at hh
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    rwa [← mul_pow,htt,one_pow]

end JordanData
end BaranJordan
