import LondonActualCoulombEvenDifference
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonCentralAbscissa (i:Fin 3):ℝ:=if i=0 then 1 else if i=1 then -1 else 0
def londonCentralCoefficient (i:Fin 3):ℝ:=if i=2 then -2 else 1

include μ in
/-- Actual even, zero-mass signed densities on separated physical
supports. Their literal Coulomb interaction is bounded by the
product of real second absolute moments times C r^(-5).
Proof: derive exact double central difference of the integral by
physical Haar reflection, zero mass/Fubini, and the actual R19
derivative estimate. No per-pair Taylor/cancellation premise. -/
theorem actual_london_signed_coulomb_pair_fourth_bound
    (a:E)(ha:0<‖a‖)(τ σ:E→ℝ)
    (hτ:Integrable τ μ)(hσ:Integrable σ μ)
    (hτeven:∀x,τ (-x)=τ x)(hσeven:∀x,σ (-x)=σ x)
    (hτ0:(∫x,τ x ∂μ)=0)(hσ0:(∫x,σ x ∂μ)=0)
    (hτSupp:∀x,‖a‖/10≤‖x‖→τ x=0)(hσSupp:∀x,‖a‖/10≤‖x‖→σ x=0)
    (hτMom:Integrable (fun x:E=>‖x‖^2* |τ x|) μ)
    (hσMom:Integrable (fun x:E=>‖x‖^2* |σ x|) μ):
    Integrable (fun p:E×E=>τ p.1*σ p.2*‖a+p.2-p.1‖⁻¹) (μ.prod μ) ∧
    |(∫p:E×E,τ p.1*σ p.2*‖a+p.2-p.1‖⁻¹ ∂μ.prod μ)|≤
       6528*(‖a‖^5)⁻¹*(∫x:E,‖x‖^2* |τ x| ∂μ)*(∫z:E,‖z‖^2* |σ z| ∂μ):=by
  let ν:=μ.prod μ
  let F:=fun t s:ℝ=>fun p:E×E=>τ p.1*σ p.2*londonCoulombRaw (a+t•p.1+s•p.2)
  let J:=fun t s=>∫p:E×E,F t s p ∂ν
  let R:=‖a‖/2
  have hR:0<R:=by unfold R; positivity
  have hMeas:∀t s:ℝ,Measurable (fun p:E×E=>londonCoulombRaw (a+t•p.1+s•p.2)):=by
    intro t s
    simp_rw [actual_london_coulomb_raw_eq]
    have H:Continuous (fun p:E×E=>‖a+t•p.1+s•p.2‖):=by fun_prop
    exact H.measurable.inv
  have hFI:∀t s:ℝ,t∈Icc (-1:ℝ) 1→s∈Icc (-1:ℝ) 1→Integrable (F t s) ν:=by
    intro t s ht hs
    apply ((hτ.abs.mul_prod hσ.abs).mul_const R⁻¹).mono'
    · exact (hτ.1.comp_fst.mul hσ.1.comp_snd).mul ((hMeas t s).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro p
      change ‖F t s p‖≤ |τ p.1| * |σ p.2| *R⁻¹
      by_cases h1:‖a‖/10≤‖p.1‖
      · simp [F,hτSupp _ h1]
      · by_cases h2:‖a‖/10≤‖p.2‖
        · simp [F,hσSupp _ h2]
        · have H:=actual_london_coulomb_path_separation a p.1 p.2 ha (le_of_not_ge h1) (le_of_not_ge h2) t s ht hs
          have hpos:0<‖a+t•p.1+s•p.2‖:=hR.trans_le H
          have HI:‖a+t•p.1+s•p.2‖⁻¹≤R⁻¹:=(inv_le_inv₀ hpos hR).2 H
          unfold F
          rw [actual_london_coulomb_raw_eq,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left HI (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  let eL: (E×E)≃ᵐ(E×E):=(MeasurableEquiv.neg E).prodCongr (MeasurableEquiv.refl E)
  let eR: (E×E)≃ᵐ(E×E):=(MeasurableEquiv.refl E).prodCongr (MeasurableEquiv.neg E)
  have hpL:MeasurePreserving eL ν ν:=(Measure.measurePreserving_neg μ).prod (MeasurePreserving.id μ)
  have hpR:MeasurePreserving eR ν ν:=(MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)
  have hJL:∀s,J (-1) s=J 1 s:=by
    intro s
    have H:=hpL.integral_comp' (F (-1) s)
    have he:∀p:E×E,F (-1) s (eL p)=F 1 s p:=by
      intro p
      change τ (-p.1)*σ p.2*londonCoulombRaw (a+(-1:ℝ)•(-p.1)+s•p.2)=_
      rw [hτeven]
      simp [F]
    simp_rw [he] at H
    exact H.symm
  have hJR:∀t,J t (-1)=J t 1:=by
    intro t
    have H:=hpR.integral_comp' (F t (-1))
    have he:∀p:E×E,F t (-1) (eR p)=F t 1 p:=by
      intro p
      change τ p.1*σ (-p.2)*londonCoulombRaw (a+t•p.1+(-1:ℝ)•(-p.2))=_
      rw [hσeven]
      simp [F]
    simp_rw [he] at H
    exact H.symm
  have hJ0L:∀s,J 0 s=0:=by
    intro s
    have he:F 0 s=fun p:E×E=>τ p.1*(σ p.2*londonCoulombRaw (a+s•p.2)):=by
      funext p; unfold F; rw [zero_smul,add_zero,mul_assoc]
    unfold J
    rw [he,integral_prod_mul τ (fun z=>σ z*londonCoulombRaw (a+s•z)),hτ0,zero_mul]
  have hJ0R:∀t,J t 0=0:=by
    intro t
    have he:F t 0=fun p:E×E=>(τ p.1*londonCoulombRaw (a+t•p.1))*σ p.2:=by
      funext p; unfold F; rw [zero_smul,add_zero]; ring
    unfold J
    rw [he,integral_prod_mul (fun x=>τ x*londonCoulombRaw (a+t•x)) σ,hσ0,mul_zero]
  let U:=fun p:E×E=>τ p.1*σ p.2*londonCoulombDoubleCentral a p.1 p.2
  let H:=fun i j:Fin 3=>fun p:E×E=>londonCentralCoefficient i*londonCentralCoefficient j*F (londonCentralAbscissa j) (londonCentralAbscissa i) p
  have hH:∀i j,Integrable (H i j) ν:=by
    intro i j
    have hh:∀k:Fin 3,londonCentralAbscissa k∈Icc (-1:ℝ) 1:=by intro k; fin_cases k <;> norm_num [londonCentralAbscissa]
    exact (hFI _ _ (hh j) (hh i)).const_mul _
  have ha0:londonCentralAbscissa 0=1:=rfl
  have ha1:londonCentralAbscissa 1=(-1):=rfl
  have ha2:londonCentralAbscissa 2=0:=rfl
  have hc0:londonCentralCoefficient 0=1:=rfl
  have hc1:londonCentralCoefficient 1=1:=rfl
  have hc2:londonCentralCoefficient 2=(-2):=rfl
  have hUeq:U=fun p:E×E=>∑i,∑j,H i j p:=by
    funext p
    simp only [Fin.sum_univ_three,U,H,ha0,ha1,ha2,hc0,hc1,hc2]
    norm_num
    unfold F londonCoulombDoubleCentral londonCentralSecond
    ring
  have hUI:Integrable U ν:=by rw [hUeq]; exact integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hH i j))
  have hUexact:(∫p:E×E,U p ∂ν)=4*J 1 1:=by
    rw [hUeq,integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hH i j))]
    have he:∀i:Fin 3,(∫p:E×E,∑j,H i j p ∂ν)=∑j,londonCentralCoefficient i*londonCentralCoefficient j*J (londonCentralAbscissa j) (londonCentralAbscissa i):=by
      intro i
      rw [integral_finset_sum _ (fun j _=>hH i j)]
      apply Finset.sum_congr rfl
      intro j _
      unfold H J
      rw [integral_const_mul]
    simp_rw [he]
    simp only [Fin.sum_univ_three,ha0,ha1,ha2,hc0,hc1,hc2,hJL,hJR,hJ0L,hJ0R]
    ring
  let C:=26112*(‖a‖^5)⁻¹
  have hC:0≤C:=by unfold C; positivity
  let A:=fun x:E=>‖x‖^2* |τ x|
  let B:=fun z:E=>‖z‖^2* |σ z|
  have hDom:Integrable (fun p:E×E=>C*(A p.1*B p.2)) ν:=(hτMom.mul_prod hσMom).const_mul _
  have hP:∀p:E×E,|U p|≤C*(A p.1*B p.2):=by
    intro p
    by_cases h1:‖a‖/10≤‖p.1‖
    · simp [U,A,hτSupp _ h1]
    · by_cases h2:‖a‖/10≤‖p.2‖
      · simp [U,B,hσSupp _ h2]
      · have H:=actual_london_coulomb_double_central_bound a p.1 p.2 ha (le_of_not_ge h1) (le_of_not_ge h2)
        change |τ p.1*σ p.2*londonCoulombDoubleCentral a p.1 p.2|≤_
        rw [abs_mul,abs_mul]
        calc
          _≤ |τ p.1| * |σ p.2| *(26112*‖p.1‖^2*‖p.2‖^2*(‖a‖^5)⁻¹):=
            mul_le_mul_of_nonneg_left H (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _=_:=by unfold C A B; ring
  have hAbs:|(∫p:E×E,U p ∂ν)|≤C*(∫x:E,A x ∂μ)*(∫z:E,B z ∂μ):=by
    have H:=integral_mono hUI.abs hDom hP
    rw [integral_const_mul,integral_prod_mul A B] at H
    exact (abs_integral_le_integral_abs).trans (H.trans_eq (by ring))
  rw [hUexact,abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ))] at hAbs
  have hEq:(fun p:E×E=>τ p.1*σ p.2*‖a+p.2-p.1‖⁻¹)=F (-1) 1:=by
    funext p
    unfold F
    rw [actual_london_coulomb_raw_eq,one_smul,neg_smul,one_smul]
    congr 2
    abel
  refine ⟨by rw [hEq]; exact hFI (-1) 1 (by norm_num) (by norm_num),?_⟩
  rw [hEq]
  change |J (-1) 1|≤_
  rw [hJL]
  unfold C A B at hAbs
  linarith only [hAbs]

#print axioms actual_london_signed_coulomb_pair_fourth_bound
end
end LondonLower
