import ASEPActualReferenceFiberPackedEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualReferenceFiberMassInner (n:ℕ) (f g:Finset Site→ℂ):ℂ:=
  ∑' A:JointDegreeRep n,star (f A.val.val.val)*g A.val.val.val

def actualReferenceFiberResolventInner (n:ℕ) (lam a:ℝ) (f g:Finset Site→ℂ):ℂ:=
  (lam:ℂ)*actualReferenceFiberMassInner n f g+(a:ℂ)*actualReferenceFiberQInner n f g

theorem actualReferenceFiberPackedInner_eq (n:ℕ) (hn:0<n) (lam a:ℝ) (hlam:0≤lam) (ha:0≤a)
    (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hfM:actualFiberMass n f≠⊤) (hfE:actualFiberEnergy n f≠⊤)
    (hgM:actualFiberMass n g≠⊤) (hgE:actualFiberEnergy n g≠⊤):
    inner ℂ (actualReferenceFiberPacked n lam a f hfM hfE) (actualReferenceFiberPacked n lam a g hgM hgE)=
      actualReferenceFiberResolventInner n lam a f g:=by
  let F:=actualReferenceFiberPacked n lam a f hfM hfE
  let G:=actualReferenceFiberPacked n lam a g hgM hgE
  have h:=lp.summable_inner (𝕜:=ℂ) F G
  change inner ℂ F G=_
  rw [lp.inner_eq_tsum,Summable.tsum_sum (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)]
  have hl:(∑' A:JointDegreeRep n,inner ℂ (F (Sum.inl A)) (G (Sum.inl A)))=(lam:ℂ)*actualReferenceFiberMassInner n f g:=by
    unfold actualReferenceFiberMassInner
    rw [←tsum_mul_left]
    apply tsum_congr;intro A
    change inner ℂ ((Real.sqrt lam:ℂ)*f A.val.val.val) ((Real.sqrt lam:ℂ)*g A.val.val.val)=_
    rw [RCLike.inner_apply]
    change (Real.sqrt lam:ℂ)*g A.val.val.val*star ((Real.sqrt lam:ℂ)*f A.val.val.val)=_
    rw [star_mul]
    have hroot:(Real.sqrt lam:ℂ)*(Real.sqrt lam:ℂ)=(lam:ℂ):=by
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt hlam]
    simp only [Complex.conj_ofReal,Complex.star_def]
    change (Real.sqrt lam:ℂ)*g A.val.val.val*(star (f A.val.val.val)*(Real.sqrt lam:ℂ))=_
    calc
      _=((Real.sqrt lam:ℂ)*(Real.sqrt lam:ℂ))*(star (f A.val.val.val)*g A.val.val.val):=by ring
      _=_:=by rw [hroot]; rfl
  have hr:(∑' e:ActualReferenceFiberBase n,inner ℂ (F (Sum.inr e)) (G (Sum.inr e)))=
    (a/2:ℝ)*(2*actualReferenceFiberQInner n f g):=by
    rw [actualReferenceFiberInnerSymmetrized n hn χ f g hf hg hχ hfM hgE]
    rw [←tsum_mul_left]
    apply tsum_congr;intro e
    change inner ℂ ((Real.sqrt (a/2):ℂ)*(f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2)))
      ((Real.sqrt (a/2):ℂ)*(g e.val.val.2-g (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2)))=_
    rw [RCLike.inner_apply]
    change (Real.sqrt (a/2):ℂ)*(g e.val.val.2-g (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2))*star ((Real.sqrt (a/2):ℂ)*(f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2)))=_
    rw [star_mul]
    have hroot:(Real.sqrt (a/2):ℂ)*(Real.sqrt (a/2):ℂ)=((a/2:ℝ):ℂ):=by
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    simp only [Complex.star_def,Complex.conj_ofReal]
    rw [←hroot]
    ring
  rw [hl,hr]
  unfold actualReferenceFiberResolventInner
  push_cast
  ring

#print axioms actualReferenceFiberPackedInner_eq
end
end ASEPTwoPin
