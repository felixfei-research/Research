import LuRowlettActualHarmonicMetricContradiction
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def complexPartial (g:ℂ→ℝ) (e:ℂ) (z:ℂ) := fderiv ℝ g z e

theorem complexPartialSupport (g:ℂ→ℝ) (e:ℂ) :
    tsupport (complexPartial g e) ⊆ tsupport g := by
  apply subset_trans _ (tsupport_fderiv_subset ℝ)
  apply closure_mono
  intro z hz
  change complexPartial g e z ≠ 0 at hz
  change fderiv ℝ g z ≠ 0
  contrapose! hz
  simp [complexPartial,hz]

theorem complexPartialCompact (g:ℂ→ℝ) (e:ℂ) (hg:HasCompactSupport g) :
    HasCompactSupport (complexPartial g e):=by
  exact hg.isCompact.of_isClosed_subset (isClosed_tsupport _) (complexPartialSupport g e)

theorem complexPartialContDiff (g:ℂ→ℝ) (e:ℂ) (hg:ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g):
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (complexPartial g e):=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

/-- Every actual compactly supported smooth annular function supplies the
test structure used by the weak Poisson construction, with the genuine
coordinate derivatives. -/
def actualCompactSmoothTest (g:ℂ→ℝ) (hg:ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hgc:HasCompactSupport g) (hgs:tsupport g⊆annulus) : AnnularSmoothTest where
  φ:=g ∘ Complex.equivRealProdCLM.symm
  dx:=complexPartial g 1 ∘ Complex.equivRealProdCLM.symm
  dy:=complexPartial g Complex.I ∘ Complex.equivRealProdCLM.symm
  φL2:=(hg.continuous.comp Complex.equivRealProdCLM.symm.continuous).memLp_of_hasCompactSupport
    (hgc.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph)
  dxL2:=((complexPartialContDiff g 1 hg).continuous.comp Complex.equivRealProdCLM.symm.continuous).memLp_of_hasCompactSupport
    ((complexPartialCompact g 1 hgc).comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph)
  dyL2:=((complexPartialContDiff g Complex.I hg).continuous.comp Complex.equivRealProdCLM.symm.continuous).memLp_of_hasCompactSupport
    ((complexPartialCompact g Complex.I hgc).comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph)
  derivX:=by
    intro x y
    have hl:HasDerivAt (fun t:ℝ=>(t:ℂ)+(y:ℂ)*Complex.I) 1 x:=by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=x)).hasDerivAt.add_const ((y:ℂ)*Complex.I)
    simpa [Function.comp_def,Complex.equivRealProdCLM_symm_apply,complexPartial] using
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hl)
  derivY:=by
    intro x y
    have hl:HasDerivAt (fun t:ℝ=>(x:ℂ)+(t:ℂ)*Complex.I) Complex.I y:=by
      simpa using (((Complex.ofRealCLM.hasFDerivAt (x:=y)).hasDerivAt.mul_const Complex.I).const_add (x:ℂ))
    simpa [Function.comp_def,Complex.equivRealProdCLM_symm_apply,complexPartial] using
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt y hl)
  cutoff:=-3
  zeroX:=by
    intro x hx y
    change g (Complex.equivRealProdCLM.symm (x,y))=0
    by_contra hn
    have hs:=hgs (subset_tsupport g (show Complex.equivRealProdCLM.symm (x,y)∈Function.support g from hn))
    have hnorm:=Complex.abs_re_le_norm (Complex.equivRealProdCLM.symm (x,y))
    simp [Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.mul_re] at hnorm
    have hb:=hs.2
    rw [Complex.equivRealProdCLM_symm_apply] at hb
    linarith [neg_le_abs x]
  zeroY:=by
    intro y hy x
    change g (Complex.equivRealProdCLM.symm (x,y))=0
    by_contra hn
    have hs:=hgs (subset_tsupport g (show Complex.equivRealProdCLM.symm (x,y)∈Function.support g from hn))
    have hnorm:=Complex.abs_im_le_norm (Complex.equivRealProdCLM.symm (x,y))
    simp [Complex.equivRealProdCLM_symm_apply,Complex.add_im,Complex.mul_im] at hnorm
    have hb:=hs.2
    rw [Complex.equivRealProdCLM_symm_apply] at hb
    linarith [neg_le_abs y]
  support:=by
    intro w hw
    have he:Complex.equivRealProdCLM.symm (w.re,w.im)=w:=by
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w)=w
      exact Complex.equivRealProdCLM.symm_apply_apply w
    change g (Complex.equivRealProdCLM.symm (w.re,w.im))=0 ∧
      complexPartial g 1 (Complex.equivRealProdCLM.symm (w.re,w.im))=0 ∧
      complexPartial g Complex.I (Complex.equivRealProdCLM.symm (w.re,w.im))=0
    rw [he]
    refine ⟨?_,?_,?_⟩
    · by_contra hn; exact hw (hgs (subset_tsupport g hn))
    · by_contra hn; exact hw (hgs (complexPartialSupport g 1 (subset_tsupport _ hn)))
    · by_contra hn; exact hw (hgs (complexPartialSupport g Complex.I (subset_tsupport _ hn)))

#print axioms complexPartialSupport
#print axioms actualCompactSmoothTest
end
end LuRowlettLogPotential
