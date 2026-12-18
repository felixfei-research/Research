import FA1FRingFlatForm
open scoped BigOperators
noncomputable section
namespace FA1FLine

def finMean {X : Type*} [Fintype X] (π f : X→ℝ) : ℝ := ∑ x,π x*f x

def finVar {X : Type*} [Fintype X] (π f : X→ℝ) : ℝ :=
  finMean π (fun x=>(f x-finMean π f)^2)

def finEntropy {X : Type*} [Fintype X] (π f : X→ℝ) : ℝ :=
  finMean π (fun x=>f x*Real.log (f x))-finMean π f*Real.log (finMean π f)

def finAbsMoment {X : Type*} [Fintype X] (π : X→ℝ) (p : ℝ) (f : X→ℝ) : ℝ :=
  finMean π (fun x=>|f x|^p)

lemma finMean_abs_norm {X : Type*} [Fintype X] {π : X→ℝ}
    (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1) (f : FiniteObs X) : |finMean π f|≤‖f‖ := by
  unfold finMean
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun x _=>show |π x*f x|≤π x*‖f‖ by
    rw [abs_mul,abs_of_nonneg (hπ x)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f x) (hπ x))
  rwa [←Finset.sum_mul,Hπ,one_mul] at H

lemma finCenteredVariance_le {X : Type*} [Fintype X] {π : X→ℝ}
    (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1) (f : FiniteObs X) : finVar π f≤(2*‖f‖)^2 := by
  unfold finVar finMean at *
  have M := finMean_abs_norm hπ Hπ f
  unfold finMean at M
  have Q := Finset.sum_le_sum (s:=Finset.univ) (fun x _=>show
      π x*(f x-∑ y,π y*f y)^2≤π x*(2*‖f‖)^2 by
    apply mul_le_mul_of_nonneg_left _ (hπ x)
    have hb := (abs_sub (f x) (∑ y,π y*f y))
    have h := norm_le_pi_norm f x
    rw [Real.norm_eq_abs] at h
    have R : |f x-(∑ y,π y*f y)|≤2*‖f‖ := by linarith only [hb,h,M]
    rw [←sq_abs (f x-(∑ y,π y*f y))]
    exact pow_le_pow_left₀ (abs_nonneg _) R 2)
  rwa [←Finset.sum_mul,Hπ,one_mul] at Q

theorem proposalP_semigroup {V X : Type*} [Fintype V] [Fintype X] (q s t : ℝ)
    (U : ProposalRule V X) (f : FiniteObs X) :
    proposalP q (s+t) U f=proposalP q s U (proposalP q t U f) := by
  unfold proposalP
  rw [add_smul,NormedSpace.exp_add_of_commute
    (((Commute.refl (proposalGeneratorMap q U)).smul_left s).smul_right t),
    ContinuousLinearMap.mul_apply]

/-- Algebraic application of general finite Poincaré decay and Gross
hypercontractivity. The supplied bounds are purely L² and Lᵖ estimates,
not pointwise or total variation estimates. -/
theorem gross_signed_pointwise_split {V X : Type*} [Fintype V] [Nonempty V] [Fintype X]
    (q : ℝ) (U : ProposalRule V X) {s t p gamma h : ℝ} (hs : 0≤s) (ht : 0≤t)
    (hp : 0<p) (π : X→ℝ) (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1)
    (x : X) (hx : Real.exp (-h)≤π x)
    (decay : ∀ f : FiniteObs X,
      finAbsMoment π 2 (proposalP q t U (fun y=>f y-finMean π f)) ≤
        (Real.exp (-gamma*t))^2 * finVar π f)
    (gross : ∀ g : FiniteObs X,
      finAbsMoment π p (proposalP q s U g) ≤ (finAbsMoment π 2 g)^(p/2))
    (f : FiniteObs X) :
    |proposalP q (s+t) U f x-finMean π f|≤
      2*‖f‖*Real.exp (-gamma*t+h/p) := by
  let g : FiniteObs X := proposalP q t U (fun y=>f y-finMean π f)
  let F := 2*‖f‖*Real.exp (-gamma*t)
  have hF : 0≤F := by dsimp [F]; positivity
  have E : proposalP q (s+t) U f x-finMean π f=proposalP q s U g x := by
    unfold g
    rw [←proposalP_semigroup]
    change _ = proposalP q (s+t) U (f-(fun _=>finMean π f)) x
    rw [map_sub,Pi.sub_apply,proposalP_const]
  have A := gross g
  have P : finAbsMoment π 2 g≤F^2 := (decay f).trans (by
    have T := mul_le_mul_of_nonneg_left (finCenteredVariance_le hπ Hπ f)
      (sq_nonneg (Real.exp (-gamma*t)))
    exact T.trans_eq (by dsimp [F]; ring))
  have NN : 0≤finAbsMoment π 2 g := Finset.sum_nonneg (fun y _=>mul_nonneg (hπ y)
    (Real.rpow_nonneg (abs_nonneg _) _))
  have T : (finAbsMoment π 2 g)^(p/2)≤F^p := by
    refine (Real.rpow_le_rpow NN P (by positivity)).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hF]
    congr 1
    ring
  have V : π x * |proposalP q s U g x|^p≤F^p := by
    refine (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun y=>π y*|proposalP q s U g y|^p) (fun y _=>
        mul_nonneg (hπ y) (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ x)).trans (A.trans T)
  let w := |proposalP q s U g x|
  have hw : 0≤w := abs_nonneg _
  have R : Real.exp (-h)*w^p≤F^p :=
    (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hw _)).trans V
  have R' : w^p≤Real.exp h*F^p := by
    have D := mul_le_mul_of_nonneg_left R (Real.exp_nonneg h)
    rwa [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at D
  have exp_id : (Real.exp (h/p))^p=Real.exp h := by
    rw [←Real.exp_mul]
    congr 1
    field_simp
  have R'' : w^p≤(Real.exp (h/p)*F)^p := by
    rwa [Real.mul_rpow (Real.exp_nonneg _) hF,exp_id]
  rw [E]
  change w≤_
  refine ((Real.rpow_le_rpow_iff hw (by positivity) hp).mp R'').trans_eq ?_
  dsimp [F]
  rw [Real.exp_add]
  ring

#print axioms gross_signed_pointwise_split
end FA1FLine
