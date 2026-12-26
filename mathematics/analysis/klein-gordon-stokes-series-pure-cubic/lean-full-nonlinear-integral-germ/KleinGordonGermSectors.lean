import KleinGordonFullAnalyticSource

open Finset
open scoped BigOperators
namespace KGActual

/-- The actual finite Fourier modes occupy a specified parity sector. -/
def ModeParity (p : Fourier) (a : ℤ) : Prop := ∀ n, n%2≠a%2→p n=0

theorem modeParity_zero (a : ℤ) : ModeParity 0 a := by intro n hn;rfl

theorem modeParity_add (p q : Fourier) (a : ℤ) (hp : ModeParity p a) (hq : ModeParity q a) : ModeParity (p+q) a := by
  intro n hn
  change p n+q n=0
  rw [hp n hn,hq n hn,add_zero]

theorem modeParity_sub (p q : Fourier) (a : ℤ) (hp : ModeParity p a) (hq : ModeParity q a) : ModeParity (p-q) a := by
  intro n hn
  change p n-q n=0
  rw [hp n hn,hq n hn,sub_zero]

theorem modeParity_sum {ι : Type*} (s : Finset ι) (f : ι→Fourier) (a : ℤ)
    (h : ∀ i∈s,ModeParity (f i) a) : ModeParity (∑ i∈s,f i) a := by
  intro n hn
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun i hi=>h i hi n hn

theorem modeParity_mul (p q : Fourier) (a b : ℤ) (hp : ModeParity p a) (hq : ModeParity q b) : ModeParity (p*q) (a+b) := by
  intro n hn
  rw [AddMonoidAlgebra.mul_apply]
  change (∑ k∈p.support,∑ l∈q.support,if k+l=n then p k*q l else 0)=0
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro l hl
  split_ifs with he
  · by_cases hpa : k%2=a%2
    · have hqb : l%2≠b%2 := by omega
      rw [hq l hqb,mul_zero]
    · rw [hp k hpa,zero_mul]
  · rfl

theorem modeParity_single (n : ℤ) (z : ℂ) : ModeParity (AddMonoidAlgebra.single n z) n := by
  intro k hk
  have hkn : k≠n := by omega
  simp [Ne.symm hkn]

theorem modeParity_congr (p : Fourier) (a b : ℤ) (h : a%2=b%2) (hp : ModeParity p a) : ModeParity p b := by
  intro n hn
  exact hp n (by omega)

theorem modeParity_scalar (z : ℂ) : ModeParity (scalarFourier z) 0 := modeParity_single 0 z

theorem modeParity_scalar_mul (p : Fourier) (a : ℤ) (z : ℂ) (hp : ModeParity p a) : ModeParity (scalarFourier z*p) a := by
  exact modeParity_congr _ _ _ (by omega) (modeParity_mul _ _ 0 a (modeParity_scalar z) hp)

theorem modeParity_central (z : ℂ) : ModeParity (central z) 1 := by
  unfold central
  exact modeParity_add _ _ _ (modeParity_single 1 z) (modeParity_congr _ (-1) 1 (by decide) (modeParity_single (-1) (-z)))

theorem modeParity_lead : ModeParity leadFourier 1 := modeParity_central leadAmplitude

theorem modeParity_diagonal (p : Fourier) (a : ℤ) (d : ℤ→ℂ) (hp : ModeParity p a) : ModeParity (diagonal d p) a := by
  intro n hn
  rw [diagonal_apply,hp n hn,mul_zero]

theorem modeParity_noncentral (p : Fourier) (a : ℤ) (hp : ModeParity p a) : ModeParity (noncentral p) a := modeParity_diagonal _ _ _ hp

theorem modeParity_borelConvolution (U V : ℕ→Fourier) (a b : ℤ)
    (hU : ∀ k,ModeParity (U k) a) (hV : ∀ k,ModeParity (V k) b) (m : ℕ) : ModeParity (borelConvolution U V m) (a+b) := by
  unfold borelConvolution
  apply modeParity_sum
  intro i hi
  exact modeParity_congr _ _ _ (by omega) (modeParity_mul _ _ a b (modeParity_scalar_mul _ _ _ (hU i)) (hV _))

theorem modeParity_borelFold (U : ℕ→Fourier) (hU : ∀ k,ModeParity (U k) 1) (j m : ℕ) :
    ModeParity (borelFold U j m) (j:ℤ) := by
  induction j generalizing m with
  | zero => exact modeParity_zero _
  | succ j ih =>
    cases j with
    | zero => exact hU m
    | succ j =>
      simp only [borelFold]
      exact modeParity_congr _ _ _ (by push_cast;omega) (modeParity_borelConvolution _ _ 1 ((j+1:ℕ):ℤ) hU ih m)

theorem modeParity_borelSource (c : ℕ→ℂ) (U : ℕ→Fourier) (hU : ∀ k,ModeParity (U k) 1) (m : ℕ) :
    ModeParity (borelSource c U m) 1 := by
  unfold borelSource
  apply modeParity_sum
  intro j hj
  split_ifs with hJ
  · have hpar : (j:ℤ)%2=1%2 := by
      obtain ⟨k,hk⟩ := hJ.2
      exact_mod_cast (by omega : (j:ℕ)%2=1)
    exact modeParity_congr _ _ _ hpar (modeParity_scalar_mul _ _ _ (modeParity_borelFold U hU j m))
  · exact modeParity_zero _

theorem constructedBorel_mode_odd (c : ℕ→ℂ) (m : ℕ) : ModeParity (constructedBorel c m) 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m<2
    · interval_cases m
      · rw [constructedBorel_zero];exact modeParity_lead
      · rw [constructedBorel_one];exact modeParity_zero _
    · rw [constructedBorel_step c m (by omega),coefficientStep]
      apply modeParity_add
      · unfold highStep
        apply modeParity_noncentral
        have hh (k : ℕ) : ModeParity (lowerPrefix c m k) 1 := by
          unfold lowerPrefix
          by_cases hk : k<m
          · rw [if_pos hk];exact ih k hk
          · rw [if_neg hk];exact modeParity_zero _
        exact modeParity_sub _ _ _ (hh _) (modeParity_borelSource c _ hh _)
      · exact modeParity_central _

/-- Actual analytic Borel coefficients and their Fourier-coordinate sums have
no even time Fourier modes. Thus the first possible noncentral resonance is
n=±3, not ±2. -/
theorem actual_wiener_even_mode_zero (c : ℕ→ℂ) (z : ℂ) (n : ℤ) (hn : n%2=0) :
    (actualWienerSeries c).sum z n=0 := by
  change (wienerSeries (constructedBorel c)).sum z n=0
  rw [wienerSeries_sum_eq_taylor]
  by_cases hs : Summable (fun m=>z^m • toWiener (constructedBorel c m))
  · change wienerCoordinate n (wienerTaylor (constructedBorel c) z)=0
    rw [wienerTaylor,(wienerCoordinate n).map_tsum hs]
    have hh (m : ℕ) : constructedBorel c m n=0 := constructedBorel_mode_odd c m n (by omega)
    simp [wienerCoordinate_apply,toWiener_apply,hh]
  · rw [wienerTaylor,tsum_eq_zero_of_not_summable hs]
    rfl

def TaylorParity (U : ℕ→Fourier) (a : ℕ) : Prop := ∀ m, m%2≠a%2→U m=0

theorem taylorParity_borelConvolution (U V : ℕ→Fourier) (a b : ℕ)
    (hU : TaylorParity U a) (hV : TaylorParity V b) : TaylorParity (borelConvolution U V) (a+b+1) := by
  intro m hm
  unfold borelConvolution
  apply Finset.sum_eq_zero
  intro i hi
  have him := Finset.mem_range.mp hi
  by_cases hpa : i%2=a%2
  · have hpb : (m-1-i)%2≠b%2 := by omega
    rw [hV _ hpb,mul_zero]
  · rw [hU _ hpa,mul_zero,zero_mul]

theorem taylorParity_borelFold (U : ℕ→Fourier) (hU : TaylorParity U 0) (j : ℕ) :
    TaylorParity (borelFold U j) (j-1) := by
  induction j with
  | zero => intro m hm;rfl
  | succ j ih =>
    cases j with
    | zero => exact hU
    | succ j =>
      have h := taylorParity_borelConvolution U (borelFold U (j+1)) 0 ((j+1)-1) hU ih
      simpa [borelFold] using h

theorem taylorParity_borelSource (c : ℕ→ℂ) (U : ℕ→Fourier) (hU : TaylorParity U 0) : TaylorParity (borelSource c U) 0 := by
  intro m hm
  unfold borelSource
  apply Finset.sum_eq_zero
  intro j hj
  split_ifs with hJ
  · have hj' : (j-1)%2=0 := by obtain ⟨k,hk⟩:=hJ.2;omega
    rw [taylorParity_borelFold U hU j m (by omega),mul_zero]
  · rfl

theorem noncentral_zero : noncentral 0=0 := by
  ext n
  rw [noncentral_apply]
  simp

theorem central_zero : central 0=0 := by simp [central]

theorem constructedBorel_taylor_even (c : ℕ→ℂ) : TaylorParity (constructedBorel c) 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm' : m<2
    · have he : m=1 := by omega
      rw [he,constructedBorel_one]
    · rw [constructedBorel_step c m (by omega)]
      let U := lowerPrefix c m
      have hU : TaylorParity U 0 := by
        intro k hk
        unfold U lowerPrefix
        by_cases hkm : k<m
        · rw [if_pos hkm,ih k hkm hk]
        · rw [if_neg hkm]
      have hH : highStep c U m=0 := by
        unfold highStep
        rw [hU (m-2) (by omega),taylorParity_borelSource c U hU m hm,sub_zero,noncentral_zero]
      have hp : TaylorParity (highExtension c U m) 0 := by
        intro k hk
        unfold highExtension
        by_cases he : k=m
        · rw [if_pos he,hH]
        · rw [if_neg he,hU k hk]
      have hz : centralStep c U m=0 := by
        unfold centralStep
        rw [taylorParity_borelSource c _ hp (m+2) (by omega)]
        simp
      change highStep c U m+central (centralStep c U m)=0
      rw [hH,hz,central_zero,add_zero]

theorem actual_wiener_germ_even (c : ℕ→ℂ) (z : ℂ) : (actualWienerSeries c).sum (-z)=(actualWienerSeries c).sum z := by
  change (wienerSeries (constructedBorel c)).sum (-z)=(wienerSeries (constructedBorel c)).sum z
  rw [wienerSeries_sum_eq_taylor,wienerSeries_sum_eq_taylor]
  unfold wienerTaylor
  apply tsum_congr
  intro m
  by_cases hm : m%2=0
  · have he : Even m := ⟨m/2,by omega⟩
    rw [he.neg_pow]
  · rw [constructedBorel_taylor_even c m (by omega),toWiener_zero,smul_zero,smul_zero]

end KGActual

#print axioms KGActual.constructedBorel_mode_odd
#print axioms KGActual.actual_wiener_even_mode_zero

#print axioms KGActual.constructedBorel_taylor_even
#print axioms KGActual.actual_wiener_germ_even
