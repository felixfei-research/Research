import LondonActualWithinGroupUpper
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

def londonSmoothSourceFactor (χ:ℝ→ℝ)(n:ℕ)(x:E):ℝ:=
  Real.exp (-Real.sqrt (‖x‖^2+(((n:ℝ)+1)⁻¹)^2)) / Real.sqrt (londonHydrogenMass μ) *
  χ (‖x‖^2*(((n:ℝ)+1)⁻¹)^2)

def londonSmoothSourceApprox (χ:ℝ→ℝ)(n:ℕ)(e:E)(p:E×E):ℝ:=
  londonDipoleAngular e p.1 p.2*londonSmoothSourceFactor μ χ n p.1*londonSmoothSourceFactor μ χ n p.2

/-- Explicit cusp regularization and expanding compact cutoff for
the physical hydrogen dipole source; preserves both odd parities. -/
def londonSmoothOddSourceCore (χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ)
    (hχout:∀t≥(1:ℝ),χ t=0)(n:ℕ)(e:E):LondonCompactOddPair E:=by
  have hA:0<((n:ℝ)+1)⁻¹:=inv_pos.mpr (by positivity)
  have hFactor:ContDiff ℝ 1 (londonSmoothSourceFactor μ χ n):=by
    unfold londonSmoothSourceFactor
    have hSq:ContDiff ℝ 1 (fun x:E=>‖x‖^2):=contDiff_norm_sq ℝ
    have hS:ContDiff ℝ 1 (fun x:E=>Real.sqrt (‖x‖^2+(((n:ℝ)+1)⁻¹)^2)):=
      (hSq.add contDiff_const).sqrt (fun x=>by positivity)
    exact ((Real.contDiff_exp.comp hS.neg).div_const _).mul (hχ.comp (hSq.mul contDiff_const))
  have hDip:ContDiff ℝ 1 (fun p:E×E=>londonDipoleAngular e p.1 p.2):=by
    unfold londonDipoleAngular
    exact (contDiff_fst.inner ℝ contDiff_snd).sub
      ((contDiff_const.mul (contDiff_const.inner ℝ contDiff_fst)).mul (contDiff_const.inner ℝ contDiff_snd))
  have hs:∀x:E,(n:ℝ)+1≤‖x‖→londonSmoothSourceFactor μ χ n x=0:=by
    intro x hx
    have H:1≤‖x‖^2*(((n:ℝ)+1)⁻¹)^2:=by
      rw [←mul_pow]
      have H:1≤‖x‖*((n:ℝ)+1)⁻¹:=by rw [←div_eq_mul_inv]; exact (one_le_div (by positivity)).2 hx
      nlinarith
    unfold londonSmoothSourceFactor
    rw [hχout _ H,mul_zero]
  refine {wave:=fun x z=>londonSmoothSourceApprox μ χ n e (x,z)
          smooth:=?_,oddLeft:=?_,oddRight:=?_,radius:=(n:ℝ)+1,radius_nonneg:=by positivity,
          suppL:=?_,suppR:=?_}
  · exact (hDip.mul (hFactor.comp contDiff_fst)).mul (hFactor.comp contDiff_snd)
  · intro x z
    unfold londonSmoothSourceApprox londonSmoothSourceFactor londonDipoleAngular
    simp only [norm_neg,inner_neg_left,inner_neg_right];ring
  · intro x z
    unfold londonSmoothSourceApprox londonSmoothSourceFactor londonDipoleAngular
    simp only [norm_neg,inner_neg_left,inner_neg_right];ring
  · intro x z hx; unfold londonSmoothSourceApprox; rw [hs x hx];ring
  · intro x z hz; unfold londonSmoothSourceApprox; rw [hs z hz];ring

/-- Actual odd source lies in L² closure of literal compact C¹ odd pair
waves. This does not appeal to abstract source closure or an assumed
density of the physical energy Hilbert space. -/
theorem actual_london_c6_source_core_closure (hDim:Module.finrank ℝ E=3)(b:I→E)
    (e:E)(he:‖e‖=1)(χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)(hχat:χ 0=1)(hχout:∀t≥(1:ℝ),χ t=0):
    ∀ε:ℝ,0<ε→∃ψ:LondonCompactOddPair E,
      ‖londonC6SourceLp μ hDim e he-londonCorePairLp μ hDim b ψ‖<ε:=by
  let F:=londonC6Source μ e
  let A:=fun n:ℕ=>londonSmoothOddSourceCore μ χ hχ hχout n e
  let f:=londonC6SourceLp μ hDim e he
  let a:=fun n:ℕ=>londonCorePairLp μ hDim b (A n)
  let g:=londonHydrogenOrbital μ
  let G:=londonSmoothSourceFactor μ χ
  have hm:0<londonHydrogenMass μ:=actual_london_hydrogen_mass_pos μ hDim
  have hGdom:∀n x,0≤G n x ∧ G n x≤g x:=by
    intro n x
    have hrad:‖x‖≤Real.sqrt (‖x‖^2+(((n:ℝ)+1)⁻¹)^2):=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))
    have hExp:Real.exp (-Real.sqrt (‖x‖^2+(((n:ℝ)+1)⁻¹)^2))≤Real.exp (-‖x‖):=
      Real.exp_le_exp.mpr (neg_le_neg hrad)
    unfold G londonSmoothSourceFactor g londonHydrogenOrbital londonHydrogenRaw
    refine ⟨mul_nonneg (by positivity) (hχ0 _),?_⟩
    calc
      _≤(Real.exp (-Real.sqrt (‖x‖^2+(((n:ℝ)+1)⁻¹)^2)) / Real.sqrt (londonHydrogenMass μ))*1:=
        mul_le_mul_of_nonneg_left (hχ1 _) (by positivity)
      _≤_:=by rw [mul_one];exact div_le_div_of_nonneg_right hExp (Real.sqrt_nonneg _)
  have hAt:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hGl:∀x:E,Tendsto (fun n=>G n x) atTop (𝓝 (g x)):=by
    intro x
    have hR:Tendsto (fun n:ℕ=>Real.sqrt (‖x‖^2+(((n:ℝ)+1)⁻¹)^2)) atTop (𝓝 ‖x‖):=by
      have H:=Real.continuous_sqrt.continuousAt.tendsto.comp ((hAt.pow 2).const_add (‖x‖^2))
      simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg x)] using H
    have hC:Tendsto (fun n:ℕ=>χ (‖x‖^2*(((n:ℝ)+1)⁻¹)^2)) atTop (𝓝 1):=by
      have H: Tendsto (fun n:ℕ=>‖x‖^2*(((n:ℝ)+1)⁻¹)^2) atTop (𝓝 0):=by simpa using (hAt.pow 2).const_mul (‖x‖^2)
      simpa [Function.comp_def,hχat] using (hχ.continuous.tendsto 0).comp H
    have hE: Tendsto (fun n:ℕ=>Real.exp (-Real.sqrt (‖x‖^2+(((n:ℝ)+1)⁻¹)^2))) atTop (𝓝 (Real.exp (-‖x‖))):=
      (Real.continuous_exp.tendsto _).comp hR.neg
    simpa [G,londonSmoothSourceFactor,g,londonHydrogenOrbital,londonHydrogenRaw] using (hE.div_const (Real.sqrt (londonHydrogenMass μ))).mul hC
  let B:=fun n:ℕ=>fun p:E×E=>(A n).wave p.1 p.2
  have hBform:∀n p,B n p=londonDipoleAngular e p.1 p.2*G n p.1*G n p.2:=by intro n p; rfl
  have hBl:∀p:E×E,Tendsto (fun n=>B n p) atTop (𝓝 (F p)):=by
    intro p
    simp_rw [hBform]
    exact ((hGl p.1).const_mul (londonDipoleAngular e p.1 p.2)).mul (hGl p.2)
  have hFmeas:Continuous F:=by unfold F londonC6Source londonDipoleAngular londonHydrogenOrbital londonHydrogenRaw;fun_prop
  have hBmeas:∀n,Continuous (B n):=fun n=>(A n).smooth.continuous
  have hDom:∀n p,‖(B n p-F p)^2‖≤F p^2:=by
    intro n p
    rw [Real.norm_of_nonneg (sq_nonneg _),hBform]
    let d:=londonDipoleAngular e p.1 p.2
    have hG0:0≤g p.1:=(hGdom n p.1).1.trans (hGdom n p.1).2
    have hG1:0≤g p.2:=(hGdom n p.2).1.trans (hGdom n p.2).2
    have hU:0≤G n p.1*G n p.2:=mul_nonneg (hGdom n p.1).1 (hGdom n p.2).1
    have hV:G n p.1*G n p.2≤g p.1*g p.2:=mul_le_mul (hGdom n p.1).2 (hGdom n p.2).2 (hGdom n p.2).1 hG0
    have hF:F p=d*g p.1*g p.2:=rfl
    rw [hF,show d*G n p.1*G n p.2-d*g p.1*g p.2=d*(G n p.1*G n p.2-g p.1*g p.2) by ring,mul_pow]
    rw [show (d*g p.1*g p.2)^2=d^2*(g p.1*g p.2)^2 by ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
    rw [←sq_abs (G n p.1*G n p.2-g p.1*g p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonpos (sub_nonpos.mpr hV)];linarith) 2
  have hFI:Integrable (fun p=>F p^2) (μ.prod μ):=
    (memLp_two_iff_integrable_sq hFmeas.aestronglyMeasurable).1 (actual_london_c6_physical_source μ hDim e he).1
  have hInt:Tendsto (fun n=>∫p:E×E,(B n p-F p)^2 ∂μ.prod μ) atTop (𝓝 0):=by
    have H:=tendsto_integral_of_dominated_convergence (fun p=>F p^2)
      (fun n=>((hBmeas n).sub hFmeas).pow 2 |>.aestronglyMeasurable) hFI
      (fun n=>Eventually.of_forall (hDom n)) (Eventually.of_forall (fun p=>((hBl p).sub tendsto_const_nhds).pow 2))
    simpa using H
  have hN:∀n,‖a n-f‖^2=(∫p:E×E,(B n p-F p)^2 ∂μ.prod μ):=by
    intro n
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    have h1:∀ᵐ p ∂μ.prod μ,(a n : E×E→ℝ) p=B n p:=
      (actual_london_smooth_compact_pair_form_domain μ hDim (A n).wave (A n).smooth (A n).radius_nonneg (A n).suppL (A n).suppR b).1.coeFn_toLp
    have h2:∀ᵐ p ∂μ.prod μ,(f:E×E→ℝ) p=F p:=
      (actual_london_c6_physical_source μ hDim e he).1.coeFn_toLp
    filter_upwards [h1,h2,Lp.coeFn_sub (a n) f] with p hp1 hp2 hp3
    rw [hp3]
    change ⟪(a n:E×E→ℝ) p-(f:E×E→ℝ) p, (a n:E×E→ℝ) p-(f:E×E→ℝ) p⟫_ℝ=_
    rw [hp1,hp2,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  intro ε hε
  have hL:Tendsto (fun n=>‖a n-f‖^2) atTop (𝓝 0):=by simpa only [hN] using hInt
  obtain ⟨n,hn⟩:∃n,‖a n-f‖^2<ε^2:=(hL.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  refine ⟨A n,?_⟩
  change ‖f-a n‖<ε
  rw [norm_sub_rev]
  nlinarith only [hn,norm_nonneg (a n-f),hε]
#print axioms actual_london_c6_source_core_closure
end
end LondonLower
