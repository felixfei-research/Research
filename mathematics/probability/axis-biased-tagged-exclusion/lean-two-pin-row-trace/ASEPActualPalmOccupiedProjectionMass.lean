import ASEPActualPalmActualArrowCoefficientExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualOccupiedPairNorm (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site)
    (g:Finset Site→ℂ) (B:Finset Site) (ha:a∉B):
    ‖actualOccupiedBlock ρ a g B‖^2+‖actualOccupiedBlock ρ a g (insert a B)‖^2≤
      ‖g B‖^2+‖g (insert a B)‖^2:=by
  unfold actualOccupiedBlock
  rw [actualVacancyBlock_empty ρ a g B ha,actualVacancyBlock_occ ρ a g (insert a B) (Finset.mem_insert_self _ _),Finset.erase_insert ha]
  let x:=g B
  let y:=g (insert a B)
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ (by linarith))
  change ‖x-((1-(ρ:ℂ))*x-(s:ℂ)*y)‖^2+‖y-((ρ:ℂ)*y-(s:ℂ)*x)‖^2≤‖x‖^2+‖y‖^2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_mul,add_zero]
  have h1:0≤(Real.sqrt (1-ρ)*x.re-Real.sqrt ρ*y.re)^2:=sq_nonneg _
  have h2:0≤(Real.sqrt (1-ρ)*x.im-Real.sqrt ρ*y.im)^2:=sq_nonneg _
  have hs1:Real.sqrt (1-ρ)*Real.sqrt ρ=s:=by unfold s;rw [mul_comm,Real.sqrt_mul hρ]
  have hx: (Real.sqrt ρ)^2=ρ:=Real.sq_sqrt hρ
  have hy: (Real.sqrt (1-ρ))^2=1-ρ:=Real.sq_sqrt (by linarith)
  nlinarith [congrArg (fun z:ℝ=>z*x.re*y.re) hs1,congrArg (fun z:ℝ=>z*x.im*y.im) hs1,
    congrArg (fun z:ℝ=>z*x.re^2) hx,congrArg (fun z:ℝ=>z*x.im^2) hx,
    congrArg (fun z:ℝ=>z*y.re^2) hy,congrArg (fun z:ℝ=>z*y.im^2) hy,
    congrArg (fun z:ℝ=>z*x.re^2) hs,congrArg (fun z:ℝ=>z*x.im^2) hs,
    congrArg (fun z:ℝ=>z*y.re^2) hs,congrArg (fun z:ℝ=>z*y.im^2) hs,
    congrArg (fun z:ℝ=>z*x.re^2) hy,congrArg (fun z:ℝ=>z*x.im^2) hy,
    congrArg (fun z:ℝ=>z*y.re^2) hx,congrArg (fun z:ℝ=>z*y.im^2) hx]

theorem actualOccupiedGlobalMassContraction (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (g:Finset Site→ℂ):
    (∑' B:Finset Site,ENNReal.ofReal (‖actualOccupiedBlock ρ a g B‖^2))≤
      ∑' B:Finset Site,ENNReal.ofReal (‖g B‖^2):=by
  rw [actualVacancyPairMassTsum a,actualVacancyPairMassTsum a]
  apply ENNReal.tsum_le_tsum
  intro B
  rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (actualOccupiedPairNorm ρ hρ hρ1 a g B.val B.property)

#print axioms actualOccupiedGlobalMassContraction
end
end ASEPTwoPin
