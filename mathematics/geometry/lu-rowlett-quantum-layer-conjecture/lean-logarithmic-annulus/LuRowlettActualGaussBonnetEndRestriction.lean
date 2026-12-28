import LuRowlettActualZeroExtensionH1Test
open Set Filter Metric Real MeasureTheory ENNReal
open scoped Topology ENNReal BigOperators
namespace LuRowlettLogPotential
noncomputable section

/-- The actual one-end and exponent restriction from the cited conformal
compactification, complete-end exponent bound and Gauss–Bonnet formula.
The cited geometric theorems providing those inputs are not re-proved. -/
theorem gaussBonnetPositiveOneEnd (g m:ℕ) (hm:0<m) (γ:Fin m→ℝ)
    (hγ:∀ i,γ i≤ -1)
    (hTot:0<2-2*(g:ℝ)+∑ i,γ i):
    g=0 ∧ m=1 ∧ ∀ i,-2<γ i ∧ γ i≤ -1:=by
  have hs:(∑ i,γ i)≤-(m:ℝ):=by
    calc
      _≤∑ _i:Fin m,(-1:ℝ):=Finset.sum_le_sum (fun i _=>hγ i)
      _=-(m:ℝ):=by simp
  have hmR:1≤(m:ℝ):=by exact_mod_cast hm
  have hg0:g=0:=by
    by_contra! hn
    have hgr:1≤(g:ℝ):=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    linarith
  have hm1:m=1:=by
    by_contra! hn
    have hm2:2≤(m:ℝ):=by exact_mod_cast (show 2≤m by omega)
    linarith [show 0≤(g:ℝ) by positivity]
  subst g
  subst m
  simp only [Nat.cast_zero,mul_zero,sub_zero,Fin.sum_univ_one] at hTot
  refine ⟨rfl,rfl,?_⟩
  intro i
  have hi:i=0:=Subsingleton.elim _ _
  rw [hi]
  exact ⟨by linarith,hγ 0⟩

/-- Preservation of the total curvature under the smoothing error, once the
actual conformal cutoffs and integration by parts are supplied. No mass
cancellation is assumed. -/
theorem smoothingLaplacianTotalZero {S:Type*} [MeasurableSpace S]
    (μ:Measure S) (Δf:S→ℝ) (hΔ:Integrable Δf μ)
    (χ Δχ:ℕ→S→ℝ) (f:S→ℝ) (B:ℝ) (_hB:0≤B)
    (hf:∀ᵐ x∂μ,|f x|≤B) (hχm:∀ n,AEStronglyMeasurable (χ n) μ)
    (hχ:∀ n,∀ᵐ x∂μ,|χ n x|≤1)
    (hχlim:∀ᵐ x∂μ,Tendsto (fun n=>χ n x) atTop (𝓝 1))
    (hΔχ:∀ n,Integrable (Δχ n) μ)
    (hProd:∀ n,Integrable (fun x=>f x*Δχ n x) μ)
    (hSmall:Tendsto (fun n=>∫ x,|Δχ n x| ∂μ) atTop (𝓝 0))
    (hIBP:∀ n,(∫ x,χ n x*Δf x ∂μ)=∫ x,f x*Δχ n x ∂μ):
    ∫ x,Δf x ∂μ=0:=by
  have hχI:∀ n,AEStronglyMeasurable (fun x=>χ n x*Δf x) μ:=fun n=>(hχm n).mul hΔ.aestronglyMeasurable
  have hDom:∀ n,∀ᵐ x∂μ,‖χ n x*Δf x‖≤‖Δf x‖:=by
    intro n
    filter_upwards [hχ n] with x hx
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have hLim:∀ᵐ x∂μ,Tendsto (fun n=>χ n x*Δf x) atTop (𝓝 (Δf x)):=hχlim.mono (fun x hx=>by simpa only [one_mul] using hx.mul tendsto_const_nhds)
  have hInt:=tendsto_integral_of_dominated_convergence (fun x=>‖Δf x‖) hχI hΔ.norm hDom hLim
  have hBound:∀ n,‖∫ x,f x*Δχ n x ∂μ‖≤B*(∫ x,|Δχ n x| ∂μ):=by
    intro n
    calc
      _≤∫ x,‖f x*Δχ n x‖ ∂μ:=norm_integral_le_integral_norm _
      _≤∫ x,B*|Δχ n x| ∂μ:=by
        apply integral_mono_ae (hProd n).norm ((hΔχ n).norm.const_mul B)
        filter_upwards [hf] with x hx
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _=_:=integral_const_mul _ _
  have hZero:Tendsto (fun n=>∫ x,f x*Δχ n x ∂μ) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _=>norm_nonneg _) hBound
    simpa only [mul_zero] using tendsto_const_nhds.mul hSmall
  have hEq:(fun n=>∫ x,χ n x*Δf x ∂μ)=(fun n=>∫ x,f x*Δχ n x ∂μ):=funext hIBP
  rw [hEq] at hInt
  exact tendsto_nhds_unique hInt hZero

#print axioms gaussBonnetPositiveOneEnd
#print axioms smoothingLaplacianTotalZero
end
end LuRowlettLogPotential
