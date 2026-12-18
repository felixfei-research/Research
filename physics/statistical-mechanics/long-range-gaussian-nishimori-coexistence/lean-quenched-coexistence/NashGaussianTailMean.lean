import NashExteriorFields
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence

set_option maxHeartbeats 1000000 in
lemma gaussian_finite_mean_abs (α β : ℝ) (E : Finset LineEdge) {δ : ℝ} (hδ : 0<δ) :
    (∫ J,|∑ e ∈ E,J e| ∂disorderLaw α β) ≤
      δ + (∑ e ∈ E,(lineVariance α e:ℝ))/(4*δ) +
        ∑ e ∈ E, |β*(lineVariance α e:ℝ)| := by
  let μ := disorderLaw α β
  letI : IsProbabilityMeasure μ := inferInstance
  let X := centeredEdge α β
  let S : Disorder→ℝ := ∑ e ∈ E,X e
  let M := ∑ e ∈ E, β*lineVariance α e
  let B := ∑ e ∈ E, |β*(lineVariance α e:ℝ)|
  have hm (e : LineEdge) : MemLp (X e) 2 μ := centeredEdge_memLp α β e
  have hi : iIndepFun X μ := centeredEdge_indep α β
  have hZ e : (∫ J,X e J ∂μ)=0 := centeredEdge_mean α β e
  have hS : MemLp S 2 μ := memLp_finset_sum' _ (fun e _=>hm e)
  have hSm : (∫ J,S J ∂μ)=0 := by
    unfold S
    simp only [Finset.sum_apply]
    rw [integral_finset_sum _ (fun e _=>(hm e).integrable (by norm_num))]
    simp [hZ]
  have hSsq : (∫ J,(S J)^2 ∂μ) = ∑ e ∈ E,(lineVariance α e:ℝ) := by
    have P : Set.Pairwise (E : Set LineEdge) fun i j=>IndepFun (X i) (X j) μ :=
      fun i _ j _ hij=>hi.indepFun hij
    have H := IndepFun.variance_sum (fun e _=>hm e) P
    change variance S μ = _ at H
    rw [variance_eq_sub hS,hSm,zero_pow (by norm_num),sub_zero] at H
    simpa [μ,X,centeredEdge_variance] using H
  have hM : |M|≤B := Finset.abs_sum_le_sum_abs ..
  have hSum (J : Disorder) : (∑ e ∈ E,J e) = S J+M := by
    simp only [S,M,Finset.sum_apply,X,centeredEdge,Finset.sum_sub_distrib,sub_add_cancel]
  have hYoung (r : ℝ) : |r| ≤ δ+r^2/(4*δ) := by
    have H := sq_nonneg (|r|-2*δ)
    rw [sub_sq,sq_abs] at H
    have hh : |r|-δ ≤ r^2/(4*δ) :=
      (le_div_iff₀ (show 0<4*δ by positivity)).2 (by nlinarith)
    linarith
  have hI : Integrable (fun J=>|∑ e ∈ E,J e|) μ := by
    simp_rw [hSum]
    exact ((hS.integrable (by norm_num)).add (integrable_const M)).abs
  let r : Disorder→ℝ := fun J => (S J)^2/(4*δ)
  let c : Disorder→ℝ := fun _=>δ
  let b : Disorder→ℝ := fun _=>B
  have ic : Integrable c μ := integrable_const δ
  have ib : Integrable b μ := integrable_const B
  have ir : Integrable r μ := hS.integrable_sq.div_const (4*δ)
  have iR : Integrable ((c+r)+b) μ := (ic.add ir).add ib
  have I := integral_mono hI iR (fun J=>by
    rw [hSum]
    change |S J+M|≤δ+(S J)^2/(4*δ)+B
    exact (abs_add_le _ _).trans (add_le_add (hYoung _) hM))
  change (∫ J,|∑ e ∈ E,J e| ∂μ) ≤ ∫ J,(c+r) J + b J ∂μ at I
  rw [integral_add (ic.add ir) ib] at I
  change (∫ J,|∑ e ∈ E,J e| ∂μ) ≤ (∫ J,c J+r J ∂μ)+(∫ J,b J ∂μ) at I
  rw [integral_add ic ir] at I
  have ec : (∫ J,c J ∂μ)=δ := by
    dsimp only [c]; rw [integral_const,measureReal_univ_eq_one,one_smul]
  have eb : (∫ J,b J ∂μ)=B := by
    dsimp only [b]; rw [integral_const,measureReal_univ_eq_one,one_smul]
  have er : (∫ J,r J ∂μ)=(∑ e ∈ E,(lineVariance α e:ℝ))/(4*δ) := by
    dsimp only [r]; rw [integral_div,hSsq]
  rw [ec,eb,er] at I
  exact I

#print axioms gaussian_finite_mean_abs
end NishimoriCoexistence
