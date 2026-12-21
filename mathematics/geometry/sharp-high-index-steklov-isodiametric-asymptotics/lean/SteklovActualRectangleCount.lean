import SteklovStripProfileMinimum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Sum

/-!
Four-sided Steklov count on an actual, centered, nonsquare rectangle,
using the classical separated multiplicity classification as a named
external spectral input. The input is the individual frequency, branch
and injective half-window coding proved in Girouard–Lagacé–Polterovich–
Savo, Lemmas 2.1, 2.4 and Theorem 2.6 and its proof. It contains no
threshold count or diameter asymptotic. Both orientations of the
oscillatory factor appear, including modes of the short sides.
-/
noncomputable section
open Set
namespace SharpSteklov

/-- A separated description of the actual spectrum of the physical
rectangle with half-sides `a>h>0`, including multiplicities. Index
`j+1` skips its one constant zero mode. A phase half-window together
with the direction of the trigonometric factor and the hyperbolic
parity identifies a separated basis vector; repetitions of an
eigenvalue across these different records are allowed. -/
structure ClassicalRectangleSeparatedSpectrum (a h : ℝ) (σ : ℕ → ℝ) : Prop where
  ordered : Monotone σ
  zero : σ 0=0
  separated : ∃ (short odd : ℕ → Bool) (phase : ℕ → ℕ) (q : ℕ → ℝ),
    Function.Injective (fun j => (short j,odd j,phase j)) ∧
      ∀ j : ℕ,0<q j ∧
        σ (j+1)=stripBranch (q j) (if short j then a else h) (odd j) ∧
        ((phase j:ℝ)*Real.pi/2<q j*(if short j then h else a) ∧
          q j*(if short j then h else a)<((phase j:ℝ)+1)*Real.pi/2)

private theorem oddDisp_above_one {x : ℝ} (hx : 0<x) : 1<oddDisp x := by
  let f (y : ℝ) := y*Real.cosh y-Real.sinh y
  have hD (z : ℝ) : HasDerivAt f (z*Real.sinh z) z := by
    have h := ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
    convert h using 1 <;> simp only [id_eq] <;> ring
  have hf : Continuous f := (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh
  have hMono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hf.continuousOn
    intro y hy
    have hY : 0<y := by simpa only [interior_Ici] using hy
    rw [(hD y).deriv]
    exact mul_pos hY (Real.sinh_pos_iff.mpr hY)
  have hPos : 0<f x := by
    have H := hMono (show (0:ℝ) ∈ Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl) (show x ∈ Ici (0:ℝ) from hx.le) hx
    simpa only [f,Real.sinh_zero,zero_mul,sub_zero] using H
  unfold oddDisp
  apply (lt_div_iff₀ (Real.sinh_pos_iff.mpr hx)).2
  change 0<x*Real.cosh x-Real.sinh x at hPos
  linarith only [hPos]

private theorem rect_sinh_lt_cosh (x : ℝ) : Real.sinh x<Real.cosh x := by
  rw [Real.sinh_eq,Real.cosh_eq]
  linarith only [Real.exp_pos (-x)]

private theorem rect_evenDisp_le_branch_at_threshold
    {h b q : ℝ} (hh : 0<h) (hB : h≤b) (hq : 0<q) (p : Bool) :
    evenDisp (q*h)≤h*stripBranch q b p := by
  cases p
  · simp only [stripBranch_eq,Bool.false_eq_true,if_false,Real.tanh_eq_sinh_div_cosh]
    change evenDisp (q*h) ≤ h*(q*evenRatio (q*b))
    have H := evenRatio_strictMono.monotone (mul_le_mul_of_nonneg_left hB hq.le)
    calc
      _ = h*(q*evenRatio (q*h)) := by unfold evenDisp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hq.le) hh.le
  · simp only [stripBranch_eq,if_true]
    have hqb : 0<q*b := mul_pos hq (hh.trans_le hB)
    have hSinh : 0<Real.sinh (q*b) := Real.sinh_pos_iff.mpr hqb
    have h1 : 1<Real.cosh (q*b)/Real.sinh (q*b) := by
      apply (lt_div_iff₀ hSinh).2
      simpa only [one_mul] using rect_sinh_lt_cosh (q*b)
    have h0 : evenRatio (q*h)<1 := by
      unfold evenRatio
      apply (div_lt_iff₀ (Real.cosh_pos _)).2
      simpa only [one_mul] using rect_sinh_lt_cosh (q*h)
    calc
      _ ≤ q*h := by
        simpa only [evenDisp,mul_one] using
          mul_le_mul_of_nonneg_left h0.le (mul_nonneg hq.le hh.le)
      _ = h*(q*1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.le hq.le) hh.le

private theorem rect_odd_thickness_mode_above_threshold {q h : ℝ} (hh : 0<h) (hq : 0<q) :
    1<h*stripBranch q h true := by
  have hE : h*stripBranch q h true = oddDisp (q*h) := by
    simp only [stripBranch_eq,if_true,oddDisp]
    rw [← mul_div_assoc,← mul_div_assoc]
    ring
  rw [hE]
  exact oddDisp_above_one (mul_pos hq hh)

private theorem rect_even_root_at_most_alpha {s : ℝ} (hs : 0<s) (hs₁ : s≤1) :
    stripRootEven s≤stripAlpha := by
  obtain ⟨hP,hE⟩ := stripRootEven_spec hs
  by_contra h
  have hL := evenDisp_strictMonoOn stripAlpha_positive hP (lt_of_not_ge h)
  rw [stripAlpha_solve,hE] at hL
  linarith only [hL,hs₁]

/-- The actual four-sided rectangle offers the following lower spectral
bound. `M` is an upper integer cap on the long-direction phase budget,
not a supplied spectral count. There are at most two additional
strictly subthreshold positive states of the opposite orientation. -/
theorem actual_four_sided_rectangle_spectral_lower
    {a h s : ℝ} {n M : ℕ} {σ : ℕ → ℝ} (hh : 0<h) (ha : h<a)
    (hS : 0<s) (hS₁ : s≤1)
    (hSpectral : ClassicalRectangleSeparatedSpectrum a h σ)
    (hBudget : 2*a*stripRootEven s/(Real.pi*h)≤(M:ℝ)) (hn : M+2<n) :
    s/h≤σ n := by
  classical
  by_contra hBad
  have hBelow : σ n<s/h := lt_of_not_ge hBad
  obtain ⟨sh,odd,k,q,hInject,hFact⟩ := hSpectral.separated
  have hα := rect_even_root_at_most_alpha hS hS₁
  have hPiHalf : (0:ℝ)<Real.pi/2 := div_pos Real.pi_pos (by norm_num)
  have hαπ : stripAlpha<Real.pi/2 := by
    linarith only [stripAlpha_lt_five_fourths,Real.pi_gt_three]
  have hqSmall (i : Fin n) : q i*h<stripRootEven s := by
    obtain ⟨hq,hσ,_,_⟩ := hFact i.val
    have hH : h≤(if sh i then a else h) := by cases sh i <;> simp [ha.le]
    have hs : σ (i.val+1)<s/h := (hSpectral.ordered (by omega)).trans_lt hBelow
    have ht : h*σ (i.val+1)<s := by
      simpa only [mul_comm] using (lt_div_iff₀ hh).mp hs
    have hB := rect_evenDisp_le_branch_at_threshold hh hH hq (odd i.val)
    rw [← hσ] at hB
    have hL := hB.trans_lt ht
    obtain ⟨hP,hE⟩ := stripRootEven_spec hS
    by_contra h
    have e := evenDisp_strictMonoOn.monotoneOn hP (mul_pos hq hh) (le_of_not_gt h)
    rw [hE] at e
    exact (not_le_of_gt hL) e
  have hLOdd (i : Fin n) (hi : sh i=false) : odd i=false := by
    cases hp : odd i
    · rfl
    · exfalso
      obtain ⟨hq,hσ,_,_⟩ := hFact i.val
      have hs : σ (i.val+1)<s/h := (hSpectral.ordered (by omega)).trans_lt hBelow
      have ht : h*σ (i.val+1)<s := by
        simpa only [mul_comm] using (lt_div_iff₀ hh).mp hs
      rw [hσ,hi,hp] at ht
      change h*stripBranch (q i.val) h true<s at ht
      linarith only [ht,hS₁,rect_odd_thickness_mode_above_threshold hh hq]
  have hLongSlot (i : Fin n) (hi : sh i=false) : k i<M := by
    obtain ⟨_,_,hk,_⟩ := hFact i.val
    rw [hi] at hk
    change (k i:ℝ)*Real.pi/2<q i*a at hk
    have hqA : q i<stripRootEven s/h := (lt_div_iff₀ hh).2 (hqSmall i)
    have hKa : ((k i:ℝ)*Real.pi/2)<(stripRootEven s/h)*a :=
      hk.trans (mul_lt_mul_of_pos_right hqA (hh.trans ha))
    have hE : (stripRootEven s/h)*a=(2*a*stripRootEven s/(Real.pi*h))*(Real.pi/2) := by
      field_simp [hh.ne',Real.pi_ne_zero] <;> ring
    rw [hE,mul_div_assoc] at hKa
    have hBound := hKa.trans_le (mul_le_mul_of_nonneg_right hBudget (div_nonneg Real.pi_pos.le (by norm_num)))
    have hK : (k i:ℝ)<(M:ℝ) := (mul_lt_mul_iff_left₀ hPiHalf).mp hBound
    exact_mod_cast hK
  have hShortSlot (i : Fin n) (hi : sh i=true) : k i=0 := by
    obtain ⟨_,_,hk,_⟩ := hFact i.val
    rw [hi] at hk
    change (k i:ℝ)*Real.pi/2<q i*h at hk
    rw [mul_div_assoc] at hk
    have he := hk.trans ((hqSmall i).trans (hα.trans_lt hαπ))
    have hK : (k i:ℝ)<1 := by
      apply (mul_lt_mul_iff_left₀ hPiHalf).1
      simpa only [one_mul] using he
    have hN : k i<1 := by exact_mod_cast hK
    omega
  let F (i : Fin n) : Fin M ⊕ Bool :=
    if hi : sh i=false then .inl ⟨k i,hLongSlot i hi⟩ else .inr (odd i)
  have hF : Function.Injective F := by
    intro i j he
    apply Fin.ext
    apply hInject
    change (sh i.val,odd i.val,k i.val)=(sh j.val,odd j.val,k j.val)
    by_cases hi : sh i=false <;> by_cases hj : sh j=false
    · have hk : k i=k j := by simpa [F,hi,hj,Fin.mk.injEq] using he
      rw [hi,hj,hLOdd i hi,hLOdd j hj,hk]
    · simp [F,hi,hj] at he
    · simp [F,hi,hj] at he
    · have hi' : sh i=true := by cases e : sh i <;> simp_all
      have hj' : sh j=true := by cases e : sh j <;> simp_all
      have ho : odd i=odd j := by simpa [F,hi,hj] using he
      rw [hi',hj',ho,hShortSlot i hi',hShortSlot j hj']
  have hSmall : n≤M+2 := by
    simpa only [Fintype.card_fin,Fintype.card_sum,Fintype.card_bool] using Fintype.card_le_of_injective F hF
  exact (not_le_of_gt hn) hSmall

#print axioms actual_four_sided_rectangle_spectral_lower
end SharpSteklov
