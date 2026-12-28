import ASEPActualHighPhysicalRadiusLog
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualCutoffDegreeScale (γ L:ℝ) (n:ℕ):ℝ:=max (((n:ℝ)+1)^γ) L

theorem actualCutoffDegreeScale_pos (γ L:ℝ) (n:ℕ):0<actualCutoffDegreeScale γ L n:=
  (Real.rpow_pos_of_pos (by positivity) _).trans_le (le_max_left _ _)

theorem actualCutoffDegreeScale_mono (γ L:ℝ) (hγ:0≤γ) (n:ℕ):
    actualCutoffDegreeScale γ L n≤actualCutoffDegreeScale γ L (n+1):=by
  unfold actualCutoffDegreeScale
  apply max_le_max _ le_rfl
  apply Real.rpow_le_rpow (by positivity) _ hγ
  push_cast
  linarith

theorem actualCutoffDegreeScale_ratio (γ L:ℝ) (hγ:γ≤1) (n:ℕ):
    actualCutoffDegreeScale γ L (n+1)≤((n:ℝ)+2)/((n:ℝ)+1)*actualCutoffDegreeScale γ L n:=by
  let x:ℝ:=(n:ℝ)+1
  let y:ℝ:=(n:ℝ)+2
  have hx:0<x:=by unfold x;positivity
  have hy:0<y:=by unfold y;positivity
  have hxy:x≤y:=by unfold x y;linarith
  have hr:1≤y/x:=(one_le_div hx).2 hxy
  have hpow:(y/x)^γ≤y/x:=by
    calc
      _≤(y/x)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hr hγ
      _=_:=Real.rpow_one _
  have he:y^γ=(y/x)^γ*x^γ:=by
    rw [←Real.mul_rpow (by positivity) hx.le]
    congr 1
    field_simp
  unfold actualCutoffDegreeScale
  push_cast
  rw [show (n:ℝ)+1+1=y by unfold y;ring]
  change max (y^γ) L≤y/x*max (x^γ) L
  apply max_le
  · rw [he]
    exact (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · have hb:0<max (x^γ) L:=(Real.rpow_pos_of_pos hx _).trans_le (le_max_left _ _)
    exact (le_max_right _ _).trans (by simpa using mul_le_mul_of_nonneg_right hr hb.le)

theorem actualCutoffFirstFactorLogDifference (γ L:ℝ) (hγ:0≤γ) (hγ1:γ≤1) (n:ℕ):
    let b:=actualCutoffDegreeScale γ L n
    let b':=actualCutoffDegreeScale γ L (n+1)
    let d:=Real.log (1+((n:ℝ)+1)/b')-Real.log (1+(n:ℝ)/b)
    0≤d ∧ d≤1/((n:ℝ)+b):=by
  intro b b' d
  have hb:0<b:=actualCutoffDegreeScale_pos γ L n
  have hb':0<b':=actualCutoffDegreeScale_pos γ L (n+1)
  have hmono:b≤b':=actualCutoffDegreeScale_mono γ L hγ n
  have hratio:b'≤((n:ℝ)+2)/((n:ℝ)+1)*b:=actualCutoffDegreeScale_ratio γ L hγ1 n
  have hn:0≤(n:ℝ):=by positivity
  have hnb:((n:ℝ)+1)*b≥(n:ℝ)*b':=by
    have h:=mul_le_mul_of_nonneg_left hratio hn
    have hx:0<(n:ℝ)+1:=by positivity
    have h1:(n:ℝ)*b'*((n:ℝ)+1)≤((n:ℝ)*((n:ℝ)+2))*b:=by
      apply (le_div_iff₀ hx).mp
      convert h using 1
      ring
    have h2:((n:ℝ)*((n:ℝ)+2))*b≤(((n:ℝ)+1)*b)*((n:ℝ)+1):=by nlinarith only [hb]
    by_contra hh
    have h3:=mul_pos (sub_pos.mpr (lt_of_not_ge hh)) hx
    nlinarith only [h1,h2,h3]
  have hlow:(n:ℝ)/b≤((n:ℝ)+1)/b':=(div_le_div_iff₀ hb hb').2 (by linarith)
  have hhigh:((n:ℝ)+1)/b'≤((n:ℝ)+1)/b:=by gcongr
  constructor
  · dsimp [d]
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  · dsimp [d]
    have hpos:0<1+(n:ℝ)/b:=by positivity
    rw [←Real.log_div (by positivity:1+((n:ℝ)+1)/b'≠0) hpos.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    have hdiv:(1+((n:ℝ)+1)/b')/(1+(n:ℝ)/b)≤(1+((n:ℝ)+1)/b)/(1+(n:ℝ)/b):=by gcongr
    have he:(1+((n:ℝ)+1)/b)/(1+(n:ℝ)/b)-1=1/((n:ℝ)+b):=by field_simp;ring
    linarith only [hdiv,he]

theorem actualCutoffSecondFactorLogDifference (γ L:ℝ) (hγ:0≤γ) (hγ1:γ≤1) (n:ℕ):
    let b:=actualCutoffDegreeScale γ L n
    let b':=actualCutoffDegreeScale γ L (n+1)
    let d:=Real.log (1+b')-Real.log (1+b)
    0≤d ∧ d≤1/((n:ℝ)+1) ∧
      (d≠0→b'=((n:ℝ)+2)^γ):=by
  intro b b' d
  have hb:0<b:=actualCutoffDegreeScale_pos γ L n
  have hb':0<b':=actualCutoffDegreeScale_pos γ L (n+1)
  have hmono:b≤b':=actualCutoffDegreeScale_mono γ L hγ n
  have hratio:b'≤((n:ℝ)+2)/((n:ℝ)+1)*b:=actualCutoffDegreeScale_ratio γ L hγ1 n
  refine ⟨?_,?_,?_⟩
  · exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  · dsimp [d]
    rw [←Real.log_div (by positivity:1+b'≠0) (by positivity:1+b≠0)]
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    have hx:0<(n:ℝ)+1:=by positivity
    have h:1+b'≤(1+b)*(((n:ℝ)+2)/((n:ℝ)+1)):=by
      have h1:1≤((n:ℝ)+2)/((n:ℝ)+1):=(one_le_div hx).2 (by linarith)
      nlinarith only [h1,hratio]
    have h2:(1+b')/(1+b)≤((n:ℝ)+2)/((n:ℝ)+1):=(div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
    have he:((n:ℝ)+2)/((n:ℝ)+1)-1=1/((n:ℝ)+1):=by field_simp;ring
    linarith only [h2,he]
  · intro hd
    by_contra h
    have hbb:b'=max (((n:ℝ)+2)^γ) L:=by unfold b' actualCutoffDegreeScale;push_cast;congr 2;ring
    rw [hbb] at h
    have hL:((n:ℝ)+2)^γ≤L:=by by_contra hh;exact h (max_eq_left (le_of_lt (lt_of_not_ge hh)))
    have hbL:b'=L:=hbb.trans (max_eq_right hL)
    have hLold:L≤b:=le_max_right _ _
    have hsame:b=b':=le_antisymm hmono (hbL.symm ▸ hLold)
    exact hd (by simp [d,hsame])

#print axioms actualCutoffFirstFactorLogDifference
#print axioms actualCutoffSecondFactorLogDifference
end
end ASEPTwoPin
