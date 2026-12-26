import KleinGordonWienerGerm

open scoped ENNReal NNReal
open Finset
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

noncomputable def wienerCoordinate (n : ℤ) : Wiener →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun p=>p n
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl } 1
    (fun p=>by simp only [one_mul];exact lp.norm_apply_le_norm (by simp) p n)

theorem wienerCoordinate_apply (n : ℤ) (p : Wiener) : wienerCoordinate n p=p n := rfl

noncomputable def wienerSeries (U : ℕ→Fourier) : FormalMultilinearSeries ℂ ℂ Wiener :=
  fun m=>ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (toWiener (U m))

theorem wienerSeries_norm (U : ℕ→Fourier) (m : ℕ) : ‖wienerSeries U m‖=fourierL1 (U m) := by
  rw [wienerSeries,ContinuousMultilinearMap.norm_mkPiRing,toWiener_norm]

theorem wienerSeries_radius_lower (U : ℕ→Fourier) (B R : ℝ) (hR : 0<R)
    (h : ∀ m,fourierL1 (U m)≤B*R^m) : ENNReal.ofReal (1/R)≤(wienerSeries U).radius := by
  let r : ℝ≥0 := ⟨1/R,by positivity⟩
  have he : ENNReal.ofReal (1/R)=(r:ℝ≥0∞) := by exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
  rw [he]
  apply FormalMultilinearSeries.le_radius_of_bound _ B
  intro m
  rw [wienerSeries_norm]
  refine (mul_le_mul_of_nonneg_right (h m) (by positivity)).trans_eq ?_
  change B*R^m*(1/R)^m=B
  have hr1 : R*(1/R)=1 := by field_simp [hR.ne']
  rw [mul_assoc,←mul_pow,hr1,one_pow,mul_one]

theorem wienerSeries_mode_hasSum (U : ℕ→Fourier) (z : ℂ) (n : ℤ)
    (hz : z∈EMetric.ball 0 (wienerSeries U).radius) :
    HasSum (fun m=>z^m*U m n) ((wienerSeries U).sum z n) := by
  have hh := (wienerCoordinate n).hasSum ((wienerSeries U).hasSum hz)
  simpa [wienerCoordinate_apply,wienerSeries,ContinuousMultilinearMap.mkPiRing_apply,toWiener_apply,lp.coeFn_smul] using hh

noncomputable def sourceWienerSeries (c : ℕ→ℂ) : FormalMultilinearSeries ℂ ℂ Wiener :=
  wienerSeries (borelSource c (constructedBorel c))

/-- The exact full coefficient Borel source also converges on a common
positive disk in the Wiener space. No estimate is assumed for the analytic
source itself. -/
theorem actual_source_common_radius (c : ℕ→ℂ) (C q : ℝ) (hC : 0≤C) (hq : 0≤q)
    (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ R : ℝ, 0<R ∧ ENNReal.ofReal (1/R)≤(actualWienerSeries c).radius ∧
      ENNReal.ofReal (1/R)≤(sourceWienerSeries c).radius := by
  obtain ⟨B,R,hB,hR,h⟩ := constructedBorel_geometric_bound c C q hC hq hc
  let S := max R (2*q*B+1)
  have hSR : R≤S := le_max_left _ _
  have hS1 : 1≤S := hR.trans hSR
  have hS : 0<S := by linarith
  have hsmall : q*B/S≤1/2 := by
    apply (div_le_iff₀ hS).mpr
    have hh : 2*q*B+1≤S := le_max_right _ _
    linarith
  have he : ∀ m,fourierL1 (constructedBorel c m)≤B*S^m := fun m=>(h m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hSR m) hB.le)
  let K := 8*C*(q*B)^3
  have hK : 0≤K := by dsimp [K];positivity
  have hG : ∀ m,fourierL1 (borelSource c (constructedBorel c) m)≤K*S^m := by
    intro m
    by_cases hm : 2≤m
    · have hsrc := borelSource_geometric c (constructedBorel c) B S C q hB.le hS hC hq hsmall hc he m hm
      refine hsrc.trans ?_
      have hmr : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
      have hK' : K/(m:ℝ)≤K := by
        apply (div_le_iff₀ hmr).mpr
        have hm1 : 1≤(m:ℝ) := by exact_mod_cast (by omega : 1≤m)
        nlinarith [mul_nonneg hK (sub_nonneg.mpr hm1)]
      exact mul_le_mul hK' (pow_le_pow_right₀ hS1 (by omega)) (by positivity) hK
    · rw [borelSource_initial_zero c (constructedBorel c) m (by omega),fourierL1_zero]
      positivity
  refine ⟨S,hS,?_,?_⟩
  · change _≤(wienerSeries (constructedBorel c)).radius
    exact wienerSeries_radius_lower _ B S hS he
  · exact wienerSeries_radius_lower _ K S hS hG

theorem constructedBorel_equation_all (c : ℕ→ℂ) (hc : c 3=1/3) (m : ℕ) (n : ℤ) :
    (if 2≤m then constructedBorel c (m-2) n else 0)-((n:ℂ)^2-1)*constructedBorel c m n =
      borelSource c (constructedBorel c) m n := by
  have hh := actual_borel_equation_all_degrees c (inverseBorel (constructedBorel c))
    (NormalizedBorel_to_series c _ (actual_normalized_borel_exists c hc)) m n
  rw [borel_inverseBorel] at hh
  exact hh

/-- Coefficient-to-analytic equality for every actual Fourier mode, on any
common disk of the two honest Wiener power series. This is the formal-source
analytic evaluation; identification with the actual straight-segment integral
is a separate step. -/
theorem actual_wiener_mode_equation (c : ℕ→ℂ) (hc : c 3=1/3) (z : ℂ) (n : ℤ)
    (hU : z∈EMetric.ball 0 (actualWienerSeries c).radius)
    (hG : z∈EMetric.ball 0 (sourceWienerSeries c).radius) :
    (z^2-((n:ℂ)^2-1))*(actualWienerSeries c).sum z n=(sourceWienerSeries c).sum z n := by
  let a : ℕ→ℂ := fun m=>z^m*constructedBorel c m n
  let b : ℕ→ℂ := fun m=>z^m*borelSource c (constructedBorel c) m n
  let d : ℕ→ℂ := fun m=>if 2≤m then z^m*constructedBorel c (m-2) n else 0
  have ha : HasSum a ((actualWienerSeries c).sum z n) := wienerSeries_mode_hasSum _ _ _ hU
  have hb : HasSum b ((sourceWienerSeries c).sum z n) := wienerSeries_mode_hasSum _ _ _ hG
  have hdshift : ∀ m,d (m+2)=z^2*a m := by
    intro m
    simp only [d,a,if_pos (by omega : 2≤m+2),Nat.add_sub_cancel,pow_add]
    ring
  have hd : Summable d := (summable_nat_add_iff 2).mp (by simpa only [hdshift] using ha.summable.mul_left (z^2))
  have hdsum : (∑' m,d m)=z^2*(∑' m,a m) := by
    have hh := hd.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at hh
    have hd0 : d 0=0 := by simp [d]
    have hd1 : d 1=0 := by simp [d]
    rw [hd0,hd1,zero_add,zero_add] at hh
    rw [←hh]
    simp only [hdshift]
    simpa only [zero_add] using ha.summable.tsum_mul_left (z^2)
  have hterm : ∀ m,b m=d m-((n:ℂ)^2-1)*a m := by
    intro m
    have he := constructedBorel_equation_all c hc m n
    unfold a b d
    by_cases hm : 2≤m
    · rw [if_pos hm] at he ⊢
      linear_combination -z^m*he
    · rw [if_neg hm] at he ⊢
      linear_combination -z^m*he
  rw [←ha.tsum_eq,←hb.tsum_eq]
  calc
    _ = z^2*(∑' m,a m)-((n:ℂ)^2-1)*(∑' m,a m) := by ring
    _ = (∑' m,d m)-∑' m,((n:ℂ)^2-1)*a m := by rw [hdsum,tsum_mul_left]
    _ = ∑' m,(d m-((n:ℂ)^2-1)*a m) := (hd.tsum_sub (ha.summable.mul_left _)).symm
    _ = _ := tsum_congr (fun m=>(hterm m).symm)

end KGActual

#print axioms KGActual.actual_source_common_radius
#print axioms KGActual.actual_wiener_mode_equation
