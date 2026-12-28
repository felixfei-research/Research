import ASEPActualVacancyProjectionAlgebra
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyPairNorm (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site)
    (g:Finset Site→ℂ) (B:Finset Site) (ha:a∉B):
    ‖actualVacancyBlock ρ a g B‖^2+‖actualVacancyBlock ρ a g (insert a B)‖^2≤
      ‖g B‖^2+‖g (insert a B)‖^2:=by
  rw [actualVacancyBlock_empty ρ a g B ha,actualVacancyBlock_occ ρ a g (insert a B) (Finset.mem_insert_self _ _),Finset.erase_insert ha]
  let x:=g B
  let y:=g (insert a B)
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ (by linarith))
  change ‖(1-(ρ:ℂ))*x-(s:ℂ)*y‖^2+‖(ρ:ℂ)*y-(s:ℂ)*x‖^2≤‖x‖^2+‖y‖^2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_mul,add_zero]
  have h1:0≤(Real.sqrt ρ*x.re+Real.sqrt (1-ρ)*y.re)^2:=sq_nonneg _
  have h2:0≤(Real.sqrt ρ*x.im+Real.sqrt (1-ρ)*y.im)^2:=sq_nonneg _
  have hs1:Real.sqrt ρ*Real.sqrt (1-ρ)=s:=by unfold s;rw [Real.sqrt_mul hρ]
  have hx: (Real.sqrt ρ)^2=ρ:=Real.sq_sqrt hρ
  have hy: (Real.sqrt (1-ρ))^2=1-ρ:=Real.sq_sqrt (by linarith)
  nlinarith [congrArg (fun z:ℝ=>z*x.re*y.re) hs1,congrArg (fun z:ℝ=>z*x.im*y.im) hs1,
    congrArg (fun z:ℝ=>z*x.re^2) hx,congrArg (fun z:ℝ=>z*x.im^2) hx,
    congrArg (fun z:ℝ=>z*y.re^2) hy,congrArg (fun z:ℝ=>z*y.im^2) hy,
    congrArg (fun z:ℝ=>z*x.re^2) hs,congrArg (fun z:ℝ=>z*x.im^2) hs,
    congrArg (fun z:ℝ=>z*y.re^2) hs,congrArg (fun z:ℝ=>z*y.im^2) hs]


def actualVacancyPairEquiv (a:Site):({B:Finset Site//a∉B} × Bool)≃Finset Site:=by
  classical
  refine ⟨fun B=>if B.2 then insert a B.1.val else B.1.val,
    fun B=>if h:a∈B then (⟨B.erase a,Finset.notMem_erase _ _⟩,true) else (⟨B,h⟩,false),?_,?_⟩
  · rintro ⟨B,b⟩
    cases b <;> simp [B.property]
  · intro B
    by_cases h:a∈B <;> simp [h,Finset.insert_erase]

theorem actualVacancyPairMassTsum (a:Site) (f:Finset Site→ℝ≥0∞):
    (∑' B,f B)=∑' B:{B:Finset Site//a∉B},(f B.val+f (insert a B.val)):=by
  rw [←(actualVacancyPairEquiv a).tsum_eq f]
  change (∑' p:{B:Finset Site//a∉B} × Bool,f (if p.2 then insert a p.1.val else p.1.val))=_
  rw [ENNReal.tsum_prod (f:=fun (B:{B:Finset Site//a∉B}) (b:Bool)=>f (if b then insert a B.val else B.val))]
  apply tsum_congr;intro B
  rw [tsum_bool]
  rfl

theorem actualVacancyGlobalMassContraction (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (g:Finset Site→ℂ):
    (∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a g B‖^2))≤
      ∑' B:Finset Site,ENNReal.ofReal (‖g B‖^2):=by
  rw [actualVacancyPairMassTsum a,actualVacancyPairMassTsum a]
  apply ENNReal.tsum_le_tsum
  intro B
  rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (actualVacancyPairNorm ρ hρ hρ1 a g B.val B.property)

#print axioms actualVacancyPairNorm
#print axioms actualVacancyPairMassTsum
#print axioms actualVacancyGlobalMassContraction
end
end ASEPTwoPin
