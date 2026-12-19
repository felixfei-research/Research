import ZwartRootedWindows
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

open Set Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

variable {Exc W : Type*} [MeasurableSpace Exc]
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [HasOuterApproxClosed W]

def HolderAround (β : ℝ) (f : ℝ→ℝ) (s : Set ℝ) :=
  ∃ C≥0, ∀ x∈s, ∀ y∈s, |f x-f y|≤C*|x-y|^β

def locallyRough (β : ℝ) (f : ℝ→ℝ) (t : ℝ) :=
  ∀ δ>0, ¬HolderAround β f (Ioo (t-δ) (t+δ))

def smallBand (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹
def largeBand (j : ℕ) : ℝ := (j:ℝ)+1

def bandEvent (β : ℝ) (read : W→ℝ→ℝ) (lo hi : W→ℝ) (j : ℕ) : Set W :=
  {w | smallBand j≤lo w ∧ hi w≤largeBand j ∧ ¬HolderAround β (read w) (Icc 0 1)}

def roughExcursion (β : ℝ) (value : Exc→ℝ→ℝ) (life : Exc→ℝ) : Set Exc :=
  {e | ∃ t δ a b, 0<t ∧ t<life e ∧ 0<δ ∧ 0<a ∧
    (∀ s∈Ioo (t-δ) (t+δ), a≤value e s ∧ value e s≤b) ∧ locallyRough β (value e) t}

lemma rough_window_of_interior {β : ℝ} (f g : ℝ→ℝ) {t s ℓ : ℝ}
    (hℓ : 0<ℓ) (hleft : s<t) (hright : t<s+ℓ) (hr : locallyRough β f t)
    (hread : ∀ v∈Icc 0 1, g v=f (s+ℓ*v)) :
    ¬HolderAround β g (Icc 0 1) := by
  rintro ⟨C,hC,hG⟩
  let δ := min (t-s) (s+ℓ-t)
  have hδ : 0<δ := lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright)
  refine hr δ hδ ⟨C*ℓ^(-β),by positivity,?_⟩
  intro x hx y hy
  let u := (x-s)/ℓ
  let v := (y-s)/ℓ
  have hbound (z : ℝ) (hz : z∈Ioo (t-δ) (t+δ)) : (z-s)/ℓ ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hz.1,min_le_left (t-s) (s+ℓ-t)]) hℓ.le,?_⟩
    exact (div_le_iff₀ hℓ).mpr (by linarith [hz.2,min_le_right (t-s) (s+ℓ-t)])
  have hu : u∈Icc 0 1 := hbound x hx
  have hv : v∈Icc 0 1 := hbound y hy
  have hU : s+ℓ*u=x := by dsimp [u]; field_simp; ring
  have hV : s+ℓ*v=y := by dsimp [v]; field_simp; ring
  have hEq : |u-v|^β = ℓ^(-β)*|x-y|^β := by
    have hv' : u-v=(x-y)/ℓ := by dsimp [u,v]; ring
    rw [hv',abs_div,abs_of_pos hℓ,div_eq_mul_inv,
      Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr hℓ.le),Real.inv_rpow hℓ.le,Real.rpow_neg hℓ.le,mul_comm]
  have h := hG u hu v hv
  rw [hread u hu,hread v hv,hU,hV,hEq,←mul_assoc] at h
  exact h

theorem each_rough_excursion_gives_band
    (β : ℝ) (value : Exc→ℝ→ℝ) (life : Exc→ℝ) (win : ℕ→Exc×ℝ→W)
    (read : W→ℝ→ℝ) (lo hi : W→ℝ)
    (hRead : ∀ j e s v, v∈Icc 0 1 → read (win j (e,s)) v=value e (s+smallBand j*v))
    (hExtrema : ∀ w a b, (∀ v∈Icc 0 1, a≤read w v ∧ read w v≤b) → a≤lo w ∧ hi w≤b)
    {e : Exc} (he : e∈roughExcursion β value life) :
    ∃ j u v, u<v ∧ Ioo u v ⊆ Prod.mk e ⁻¹'
      (win j ⁻¹' bandEvent β read lo hi j ∩ allowedStarts life (smallBand j)) := by
  obtain ⟨t,δ,a,b,ht,hL,hδ,ha,hBand,hrough⟩ := he
  let d := min (min t (life e-t)) (min δ a)
  have hd : 0<d := lt_min (lt_min ht (sub_pos.mpr hL)) (lt_min hδ ha)
  obtain ⟨j,hj⟩ := exists_nat_gt (max b d⁻¹)
  let ℓ := smallBand j
  have hℓ : 0<ℓ := by unfold ℓ smallBand; positivity
  have hℓd : ℓ<d := by
    have hgt : d⁻¹<(j:ℝ)+1 := (lt_of_le_of_lt (le_max_right _ _) hj).trans (by linarith)
    have h' : (1/d:ℝ)<(j:ℝ)+1 := by simpa [one_div] using hgt
    have hh : 1<((j:ℝ)+1)*d := (div_lt_iff₀ hd).mp h'
    change (((j:ℝ)+1)⁻¹)<d
    rw [← one_div]
    exact (div_lt_iff₀ (by positivity : (0:ℝ)<(j:ℝ)+1)).mpr (by simpa [mul_comm] using hh)
  have hbig : b≤largeBand j := by have := (le_max_left b d⁻¹).trans_lt hj; unfold largeBand; linarith
  have hlow : ℓ≤a := hℓd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ : ℓ<t := hℓd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hζ : ℓ<life e-t := hℓd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdel : ℓ<δ := hℓd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨j,t-3*ℓ/4,t-ℓ/4,by linarith,?_⟩
  intro s hs
  have hleft : s<t := by linarith [hs.2]
  have hright : t<s+ℓ := by linarith [hs.1]
  refine ⟨?_,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
  have hbnd := hExtrema (win j (e,s)) a b (by
    intro w hw
    rw [hRead j e s w hw]
    have hw₁ : 0≤ℓ*w := mul_nonneg hℓ.le hw.1
    have hw₂ : ℓ*w≤ℓ := by simpa using mul_le_mul_of_nonneg_left hw.2 hℓ.le
    exact hBand _ ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  exact ⟨hlow.trans hbnd.1,hbnd.2.trans hbig,
    rough_window_of_interior _ _ hℓ hleft hright hrough (hRead j e s)⟩
end
end ZwartFixed
