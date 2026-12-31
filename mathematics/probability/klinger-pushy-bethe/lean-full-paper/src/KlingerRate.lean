import KlingerStirlingMass

noncomputable section
open Set
namespace PushyBethe

theorem rangeRate_deriv (D : ℕ) (hD : 2≤D) (p : ℝ) :
    deriv (rangeRate D) p=binomialBase D*(1-p)^(D-2)*(1-(D:ℝ)*p) := by
  have h1 := (((hasDerivAt_id p).const_mul (binomialBase D)).mul
    (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)).pow (D-1))).deriv
  change deriv (rangeRate D) p=_ at h1
  rw [h1]
  have he : D-1=D-2+1 := by omega
  have hh : D-1-1=D-2 := by omega
  rw [hh]
  nth_rw 1 [he,pow_succ]
  push_cast [Nat.cast_sub (by omega : 1≤D)]
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
  ring

theorem rangeRate_critical (D : ℕ) (hD : 2≤D) :
    rangeRate D (1/(D:ℝ))=1 := by
  have hd : (2:ℝ)≤D := by exact_mod_cast hD
  have hn : (D:ℝ)≠0 := by positivity
  have hne : (D:ℝ)-1≠0 := by linarith
  have he : 1-1/(D:ℝ)=((D:ℝ)-1)/D := by field_simp
  rw [rangeRate,binomialBase,he,div_pow]
  have hh : D=D-1+1 := by omega
  have hpow : (D:ℝ)^D=(D:ℝ)^(D-1)*(D:ℝ) := by
    rw [←pow_succ]
    congr 1
  rw [hpow]
  field_simp

theorem rangeRate_le_one_unique (D : ℕ) (hD : 2≤D) (p : ℝ) (hp : p∈Icc 0 1) :
    rangeRate D p≤1 ∧ (rangeRate D p=1 ↔ p=1/(D:ℝ)) := by
  have hd : (2:ℝ)≤D := by exact_mod_cast hD
  have hd0 : (0:ℝ)<D := by positivity
  have hd1 : (0:ℝ)<D-1 := by linarith
  let q : ℝ:=1/(D:ℝ)
  have hq : q∈Ioo 0 1 := ⟨by dsimp [q]; positivity,by dsimp [q]; apply (div_lt_iff₀ hd0).mpr; linarith⟩
  have hc : Continuous (rangeRate D) := by unfold rangeRate; fun_prop
  have hmono : StrictMonoOn (rangeRate D) (Icc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [rangeRate_deriv D hD]
    have h1 : 0<1-x := by linarith [hx.2,hq.2]
    have h2 : 0<1-(D:ℝ)*x := by
      have h: x<1/(D:ℝ):=hx.2
      have he := (lt_div_iff₀ hd0).mp h
      nlinarith
    unfold binomialBase
    positivity
  have hanti : StrictAntiOn (rangeRate D) (Icc q 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [rangeRate_deriv D hD]
    have h1 : 0<1-x := by linarith [hx.2]
    have h2 : 1-(D:ℝ)*x<0 := by
      have h:1/(D:ℝ)<x:=hx.1
      have he := (div_lt_iff₀ hd0).mp h
      nlinarith
    apply mul_neg_of_pos_of_neg _ h2
    unfold binomialBase; positivity
  have hcrit : rangeRate D q=1 := rangeRate_critical D hD
  have hmax : p ≠ q → rangeRate D p<1 := by
    intro hn
    rcases lt_or_gt_of_ne hn with h|h
    · rw [←hcrit]
      exact hmono ⟨hp.1,h.le⟩ ⟨hq.1.le,le_rfl⟩ h
    · rw [←hcrit]
      exact hanti ⟨le_rfl,hq.2.le⟩ ⟨h.le,hp.2⟩ h
  by_cases he:p=q
  · rw [he,hcrit]; simp [q] 
  · exact ⟨(hmax he).le,⟨fun h=>False.elim ((hmax he).ne h),fun h=>False.elim (he h)⟩⟩

#print axioms rangeRate_le_one_unique
end PushyBethe
