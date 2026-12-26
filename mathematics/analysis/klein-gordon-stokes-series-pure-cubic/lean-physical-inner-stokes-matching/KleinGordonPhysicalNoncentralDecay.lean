import KleinGordonPhysicalNonlinearLinearization

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

/-- Physical noncentral decay with every genuine odd Fourier oscillator
retained; forcing at all frequencies is integrated in the Wiener norm. -/
theorem physical_noncentral_decay
    (D D1 F : ℝ→Wiener) (R M M1 J : ℝ) (hR : 0<R) (hM : 0≤M)
    (hM1 : 0≤M1) (hJ : 0≤J)
    (hDc : ∀ n,∀ t>R, HasDerivAt (fun t=>D t n) (D1 t n) t)
    (hD1c : ∀ n,∀ t>R, HasDerivAt (fun t=>D1 t n) (F t n-((n:ℂ)^2-1)*D t n) t)
    (hOdd : ∀ t>R,∀ n : ℤ,n%2≠1→D t n=0)
    (hD : ∀ t>R,‖D t‖≤M/t^3) (hD1 : ∀ t>R,‖D1 t‖≤M1/t^4)
    (hFc : ContinuousOn F (Ioi R)) (hF : ∀ t>R,‖F t‖≤J/t^5) :
    ∀ x>R,‖physicalCentralComplement (D x)‖≤J/(4*x^4) := by
  intro x hx
  have hxp := hR.trans hx
  let S : Set ℤ := {n|n%2=1 ∧ n≠1 ∧ n≠ -1}
  let ω : ℤ→ℝ := fun n=>Real.sqrt ((n:ℝ)^2-1)
  have hLam (n : ℤ) (hn : n∈S) : 8≤(n:ℝ)^2-1 := by
    have hh : n≤ -3 ∨ 3≤n := by
      have h := hn.1;have h1 := hn.2.1;have h2 := hn.2.2
      omega
    rcases hh with h|h
    · have h' : (n:ℝ)≤ -3 := by exact_mod_cast h
      nlinarith
    · have h' : (3:ℝ)≤n := by exact_mod_cast h
      nlinarith
  have hω (n : ℤ) (hn : n∈S) : 1≤ω n := by
    have hs := Real.sq_sqrt (show 0≤(n:ℝ)^2-1 by linarith [hLam n hn])
    change 1≤Real.sqrt ((n:ℝ)^2-1)
    nlinarith [Real.sqrt_nonneg ((n:ℝ)^2-1),hLam n hn]
  have hwc (n : ℤ) (hn : n∈S) : ((ω n:ℝ):ℂ)^2=(n:ℂ)^2-1 := by
    have hs := Real.sq_sqrt (show 0≤(n:ℝ)^2-1 by linarith [hLam n hn])
    unfold ω
    exact_mod_cast hs
  let d := fun t=>physicalCentralComplement (D t)
  let d1 := fun t=>physicalCentralComplement (D1 t)
  have hId (n : ℤ) (hn : n∈S) (v : Wiener) : physicalCentralComplement v n=v n := by
    rw [physicalCentralComplement_apply,if_neg (not_or.mpr hn.2),one_mul]
  have hTd (n : ℤ) (hn : n∈S) : Tendsto (fun t=>d t n) atTop (nhds 0) := by
    apply tendsto_zero_of_inverse_power_bound _ R M (-3) (by norm_num)
    intro t ht
    rw [show d t n=D t n from hId n hn _]
    refine (lp.norm_apply_le_norm (by simp) (D t) n).trans ((hD t ht).trans_eq ?_)
    rw [Real.rpow_neg_ofNat];simp only [zpow_neg,zpow_natCast];field_simp
  have hTd1 (n : ℤ) (hn : n∈S) : Tendsto (fun t=>d1 t n) atTop (nhds 0) := by
    apply tendsto_zero_of_inverse_power_bound _ R M1 (-4) (by norm_num)
    intro t ht
    rw [show d1 t n=D1 t n from hId n hn _]
    refine (lp.norm_apply_le_norm (by simp) (D1 t) n).trans ((hD1 t ht).trans_eq ?_)
    rw [Real.rpow_neg_ofNat];simp only [zpow_neg,zpow_natCast];field_simp
  have hi0 := (integrableOn_Ioi_rpow_of_lt (a:=(-5:ℝ)) (by norm_num) hxp).const_mul J
  have hpow (t : ℝ) (ht : x<t) : J/t^5=J*t^(-5:ℝ) := by
    rw [Real.rpow_neg_ofNat];simp only [zpow_neg,zpow_natCast];field_simp
  have hi : IntegrableOn F (Ioi x) := by
    apply hi0.mono' ((hFc.mono (fun t ht=>show R<t from hx.trans ht)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=x))] with t ht
    exact (hF t (hx.trans ht)).trans_eq (hpow t ht)
  have hb : ‖d x‖≤∫ t in Ioi x,‖F t‖ := by
    refine wiener_oscillator_inverse_bound d d1 F x S ω hω ?_ ?_ hTd hTd1 hi ?_
    · intro n hn t ht
      have he : (fun t=>d t n)=(fun t=>D t n) := funext (fun t=>hId n hn _)
      rw [he,show d1 t n=D1 t n from hId n hn _]
      exact hDc n t (hx.trans_le ht)
    · intro n hn t ht
      have he : (fun t=>d1 t n)=(fun t=>D1 t n) := funext (fun t=>hId n hn _)
      rw [he,show d t n=D t n from hId n hn _,hwc n hn]
      exact hD1c n t (hx.trans_le ht)
    · intro n hn
      unfold d
      rw [physicalCentralComplement_apply]
      by_cases hc : n=1 ∨ n= -1
      · simp [hc]
      · have hn' : n%2≠1 := fun ho=>hn ⟨ho,(not_or.mp hc)⟩
        rw [hOdd x hx n hn',mul_zero]
  refine hb.trans ((integral_mono_ae hi.norm hi0 (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=x))] with t ht
    exact (hF t (hx.trans ht)).trans_eq (hpow t ht))).trans_eq ?_)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hxp]
  norm_num
  field_simp

end KGActual
#print axioms KGActual.physical_noncentral_decay
