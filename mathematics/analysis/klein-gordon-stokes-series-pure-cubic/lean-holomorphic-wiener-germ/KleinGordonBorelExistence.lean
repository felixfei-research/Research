import KleinGordonGermTriangularBound

open Finset
open scoped BigOperators
namespace KGActual

noncomputable def reflection : Fourier ≃ₐ[ℂ] Fourier :=
  AddMonoidAlgebra.domCongr ℂ ℂ (AddEquiv.neg ℤ)

theorem reflection_apply (p : Fourier) (n : ℤ) : reflection p n=p (-n) := by
  rw [reflection, AddMonoidAlgebra.domCongr_apply]
  rfl

theorem reflection_scalar (z : ℂ) : reflection (scalarFourier z)=scalarFourier z := by
  unfold reflection scalarFourier
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

theorem reflection_lead : reflection leadFourier = -leadFourier := by
  unfold reflection leadFourier
  rw [map_add, AddMonoidAlgebra.domCongr_single,AddMonoidAlgebra.domCongr_single,neg_add]
  change AddMonoidAlgebra.single (-1) leadAmplitude + AddMonoidAlgebra.single 1 (-leadAmplitude) = _
  simp only [← AddMonoidAlgebra.single_neg,neg_neg,add_comm]

theorem reflection_convolution (U V : ℕ → Fourier) (m : ℕ) :
    reflection (borelConvolution U V m)=borelConvolution (fun k=>reflection (U k)) (fun k=>reflection (V k)) m := by
  simp only [borelConvolution,map_sum,map_mul,reflection_scalar]

theorem reflection_fold (U : ℕ → Fourier) (j m : ℕ) :
    reflection (borelFold U j m)=borelFold (fun k=>reflection (U k)) j m := by
  induction j generalizing m with
  | zero => simp [borelFold]
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [borelFold,reflection_convolution]
      congr 1
      funext k
      exact ih k

theorem borelFold_neg (U : ℕ → Fourier) (j m : ℕ) :
    borelFold (fun k=>-U k) j m = (-1:Fourier)^j*borelFold U j m := by
  induction j generalizing m with
  | zero => simp [borelFold]
  | succ j ih =>
    cases j with
    | zero => simp [borelFold]
    | succ j =>
      simp only [borelFold,borelConvolution,ih,pow_succ,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem borelSource_odd (c : ℕ → ℂ) (U : ℕ → Fourier) (h : ∀ k, reflection (U k) = -U k) (m : ℕ) :
    reflection (borelSource c U m) = -borelSource c U m := by
  simp only [borelSource,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with hJ
  · rw [map_mul,reflection_scalar,reflection_fold]
    simp only [h,borelFold_neg,hJ.2.neg_one_pow,neg_one_mul,mul_neg]
  · simp

theorem borelSource_lower (c : ℕ → ℂ) (U V : ℕ → Fourier) (k m : ℕ)
    (h : ∀ j<k, U j=V j) (hm : m<k+2) : borelSource c U m=borelSource c V m := by
  have hfd : PowerSeries.X ∣ inverseBorel U := PowerSeries.X_dvd_iff.mpr (by rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,inverseBorel_zero])
  have hgd : PowerSeries.X ∣ inverseBorel V := PowerSeries.X_dvd_iff.mpr (by rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,inverseBorel_zero])
  have hd := inverseBorel_difference_divisible U V k h
  have hs := Formal.sourceCoeff_triangular (fun j=>scalarFourier (c j)) (inverseBorel U) (inverseBorel V) (k+1) (m+1) hfd hgd hd (by omega)
  have hU := borelSource_exact c (inverseBorel U) (inverseBorel_zero U) m
  have hV := borelSource_exact c (inverseBorel V) (inverseBorel_zero V) m
  rw [borel_inverseBorel] at hU hV
  rw [hU,hV,hs]

/-- Multiplication by an arbitrary mode-dependent scalar, on the finite Fourier support. -/
noncomputable def diagonal (a : ℤ → ℂ) (p : Fourier) : Fourier :=
  p.sum fun n z => AddMonoidAlgebra.single n (a n*z)

theorem diagonal_apply (a : ℤ→ℂ) (p : Fourier) (n : ℤ) : diagonal a p n = a n*p n := by
  unfold diagonal
  rw [Finsupp.sum_apply,Finsupp.sum_eq_single n]
  · simp
  · intro b hb hbn
    simp [hbn]
  · intro hz; simp

theorem diagonal_odd (a : ℤ→ℂ) (p : Fourier) (ha : ∀ n, a (-n)=a n) (hp : reflection p = -p) :
    reflection (diagonal a p)= -diagonal a p := by
  ext n
  have hn := congrArg (fun q : Fourier=>q n) hp
  change reflection p n = (-p) n at hn
  rw [reflection_apply] at hn
  change p (-n) = -p n at hn
  rw [reflection_apply,diagonal_apply,ha,hn]
  change a n * (-p n) = -(diagonal a p) n
  rw [diagonal_apply,mul_neg]

noncomputable def noncentral (p : Fourier) : Fourier := diagonal (fun n=> if n=1 ∨ n= -1 then 0 else 1/((n:ℂ)^2-1)) p

theorem noncentral_apply (p : Fourier) (n : ℤ) : noncentral p n = (if n=1 ∨ n= -1 then 0 else 1/((n:ℂ)^2-1))*p n := diagonal_apply _ _ _

theorem noncentral_odd (p : Fourier) (hp : reflection p= -p) : reflection (noncentral p)= -noncentral p := by
  apply diagonal_odd _ _ _ hp
  intro n
  have h : (-n=1 ∨ -n= -1) ↔ (n=1 ∨ n= -1) := by omega
  push_cast
  by_cases hy : n=1 ∨ n= -1
  · rw [if_pos (h.mpr hy),if_pos hy]
  · rw [if_neg (fun hc=>hy (h.mp hc)),if_neg hy,neg_sq]

noncomputable def central (z : ℂ) : Fourier := AddMonoidAlgebra.single 1 z + AddMonoidAlgebra.single (-1) (-z)

theorem central_apply_one (z : ℂ) : central z 1=z := by simp [central]

theorem central_apply_neg_one (z : ℂ) : central z (-1)= -z := by simp [central]

theorem central_apply_other (z : ℂ) (n : ℤ) (h1 : n≠1) (h2 : n≠ -1) : central z n=0 := by
  simp [central,Ne.symm h1,Ne.symm h2]

theorem central_odd (z : ℂ) : reflection (central z)= -central z := by
  unfold reflection central
  rw [map_add, AddMonoidAlgebra.domCongr_single,AddMonoidAlgebra.domCongr_single,neg_add]
  change AddMonoidAlgebra.single (-1) z + AddMonoidAlgebra.single 1 (-z) = _
  simp only [← AddMonoidAlgebra.single_neg,neg_neg,add_comm]

/-- Extend a fixed finite prefix to the next degree using only the lower
coefficients, solving the actual noncentral and central equations separately. -/
noncomputable def highStep (c : ℕ → ℂ) (U : ℕ → Fourier) (m : ℕ) : Fourier :=
  noncentral (U (m-2)-borelSource c U m)

noncomputable def highExtension (c : ℕ → ℂ) (U : ℕ → Fourier) (m : ℕ) : ℕ → Fourier :=
  fun k=> if k=m then highStep c U m else U k

noncomputable def centralStep (c : ℕ → ℂ) (U : ℕ → Fourier) (m : ℕ) : ℂ :=
  (borelSource c (highExtension c U m) (m+2)) 1 / (1-6/(((m:ℂ)+1)*((m:ℂ)+2)))

noncomputable def coefficientStep (c : ℕ → ℂ) (U : ℕ → Fourier) (m : ℕ) : Fourier :=
  highStep c U m + central (centralStep c U m)

theorem highStep_central_zero (c : ℕ → ℂ) (U : ℕ→Fourier) (m : ℕ) : highStep c U m 1=0 := by
  simp [highStep,noncentral_apply]

theorem highStep_odd (c : ℕ → ℂ) (U : ℕ→Fourier) (m : ℕ) (h : ∀ k, reflection (U k)= -U k) :
    reflection (highStep c U m)= -highStep c U m := by
  apply noncentral_odd
  rw [map_sub,h,borelSource_odd c U h]
  abel

theorem coefficientStep_odd (c : ℕ → ℂ) (U : ℕ→Fourier) (m : ℕ) (h : ∀ k, reflection (U k)= -U k) :
    reflection (coefficientStep c U m)= -coefficientStep c U m := by
  rw [coefficientStep,map_add,highStep_odd c U m h,central_odd,neg_add]

theorem coefficientStep_noncentral (c : ℕ → ℂ) (U : ℕ→Fourier) (m : ℕ) (n : ℤ) (h1 : n≠1) (h2 : n≠ -1) :
    ((n:ℂ)^2-1)*coefficientStep c U m n = U (m-2) n-borelSource c U m n := by
  unfold coefficientStep highStep
  change ((n:ℂ)^2-1)*(noncentral (U (m-2)-borelSource c U m) n+central (centralStep c U m) n)=_
  rw [noncentral_apply,central_apply_other _ _ h1 h2,add_zero]
  simp only [h1,h2,or_self,if_false]
  change ((n:ℂ)^2-1)*(1/((n:ℂ)^2-1)*(U (m-2) n-borelSource c U m n))=_
  field_simp [mode_factor_nonzero n h1 h2]

theorem coefficientStep_one (c : ℕ → ℂ) (U : ℕ→Fourier) (m : ℕ) : coefficientStep c U m 1=centralStep c U m := by
  unfold coefficientStep
  change highStep c U m 1+central (centralStep c U m) 1=_
  rw [highStep_central_zero,central_apply_one,zero_add]

theorem central_denom_nonzero (m : ℕ) (hm : 2≤m) : 1-6/(((m:ℂ)+1)*((m:ℂ)+2))≠0 := by
  have hp : (((m:ℂ)+1)*((m:ℂ)+2))≠0 := by
    have hr : ((m:ℝ)+1)*((m:ℝ)+2)≠0 := by positivity
    exact_mod_cast hr
  intro he
  have hh : ((m:ℂ)+1)*((m:ℂ)+2)=6 := by
    have h := sub_eq_zero.mp he
    have hd := (div_eq_iff hp).mp h.symm
    linear_combination -hd
  have hr : ((m:ℝ)+1)*((m:ℝ)+2)=6 := by exact_mod_cast hh
  have hmr : 2≤(m:ℝ) := by exact_mod_cast hm
  nlinarith [sq_nonneg ((m:ℝ)-2)]

/-- With the lower Taylor prefix held fixed, the explicit central correction
solves the genuine full source equation at m+2. -/
theorem coefficientStep_central (c : ℕ → ℂ) (hc : c 3=1/3) (U : ℕ→Fourier) (m : ℕ)
    (hm : 2≤m) (h0 : U 0=leadFourier) (V : ℕ→Fourier)
    (hlow : ∀ i<m,V i=U i) (hVm : V m=coefficientStep c U m) :
    borelSource c V (m+2) 1=V m 1 := by
  let H := highExtension c U m
  have hlow' : ∀ i<m,V i=H i := by
    intro i hi
    simp [H,highExtension,ne_of_lt hi,hlow i hi]
  have hv0 := (hlow 0 (by omega)).trans h0
  have hH : H m=highStep c U m := by simp [H,highExtension]
  have hdiff : V m-H m=central (centralStep c U m) := by
    rw [hVm,hH,coefficientStep]
    abel
  have hh := actual_borelSource_first_difference c hc V H m hm hv0 hlow'
  rw [hdiff] at hh
  have hco := congrArg (fun p : Fourier=>p 1) hh
  change borelSource c V (m+2) 1-borelSource c H (m+2) 1=
    (scalarFourier (1/(((m:ℂ)+1)*((m:ℂ)+2)))*(leadFourier^2*central (centralStep c U m))) 1 at hco
  rw [scalarFourier_apply_mul,leadFourier_sq_central] at hco
  · rw [central_apply_one] at hco
    rw [hVm,coefficientStep_one]
    have hden := central_denom_nonzero m hm
    have hhstep : centralStep c U m*(1-6/(((m:ℂ)+1)*((m:ℂ)+2)))=borelSource c H (m+2) 1 := by
      unfold centralStep H
      exact div_mul_cancel₀ _ hden
    linear_combination hco-hhstep
  · rw [central_apply_neg_one,central_apply_one]
  · exact central_apply_other _ 3 (by decide) (by decide)

/-- A completely explicit all-degree normalized formal Borel coefficient
sequence. Each coefficient uses only previously defined coefficients. -/
noncomputable def constructedBorel (c : ℕ→ℂ) (m : ℕ) : Fourier :=
  if m=0 then leadFourier else if m=1 then 0 else
    coefficientStep c (fun k=>if _h:k<m then constructedBorel c k else 0) m
termination_by m

theorem constructedBorel_zero (c : ℕ→ℂ) : constructedBorel c 0=leadFourier := by
  rw [constructedBorel,if_pos rfl]

theorem constructedBorel_one (c : ℕ→ℂ) : constructedBorel c 1=0 := by
  rw [constructedBorel,if_neg (by decide : (1:ℕ)≠0),if_pos rfl]

noncomputable def lowerPrefix (c : ℕ→ℂ) (m : ℕ) : ℕ→Fourier :=
  fun k=>if k<m then constructedBorel c k else 0

theorem constructedBorel_step (c : ℕ→ℂ) (m : ℕ) (hm : 2≤m) :
    constructedBorel c m=coefficientStep c (lowerPrefix c m) m := by
  rw [constructedBorel,if_neg (by omega : m≠0),if_neg (by omega : m≠1)]
  rfl

theorem constructedBorel_odd (c : ℕ→ℂ) (m : ℕ) : reflection (constructedBorel c m)= -constructedBorel c m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m<2
    · interval_cases m
      · rw [constructedBorel_zero,reflection_lead]
      · rw [constructedBorel_one,map_zero,neg_zero]
    · have hs := constructedBorel_step c m (by omega)
      rw [hs]
      apply coefficientStep_odd
      intro k
      unfold lowerPrefix
      by_cases hk : k<m
      · rw [if_pos hk,ih k hk]
      · rw [if_neg hk,map_zero,neg_zero]

theorem constructedBorel_low (c : ℕ→ℂ) (m i : ℕ) (h : i<m) : constructedBorel c i=lowerPrefix c m i := by
  simp [lowerPrefix,h]

theorem constructedBorel_noncentral (c : ℕ→ℂ) (m : ℕ) (hm : 2≤m) (n : ℤ) (h1 : n≠1) (h2 : n≠ -1) :
    constructedBorel c (m-2) n-((n:ℂ)^2-1)*constructedBorel c m n = borelSource c (constructedBorel c) m n := by
  have he := coefficientStep_noncentral c (lowerPrefix c m) m n h1 h2
  rw [←constructedBorel_step c m hm,←constructedBorel_low c m (m-2) (by omega)] at he
  have hs := borelSource_lower c (constructedBorel c) (lowerPrefix c m) m m (constructedBorel_low c m) (by omega)
  rw [←hs] at he
  linear_combination -he

theorem constructedBorel_central_tail (c : ℕ→ℂ) (hc : c 3=1/3) (m : ℕ) (hm : 2≤m) :
    borelSource c (constructedBorel c) (m+2) 1=constructedBorel c m 1 := by
  exact coefficientStep_central c hc (lowerPrefix c m) m hm
    (by rw [←constructedBorel_low c m 0 (by omega),constructedBorel_zero])
    (constructedBorel c) (constructedBorel_low c m) (constructedBorel_step c m hm)

-- The first two central equations are respectively the leading cancellation
-- and the vanishing translation coefficient of the actual normalization.
theorem borelSource_degree_two (c : ℕ→ℂ) (hc : c 3=1/3) (U : ℕ→Fourier) (h0 : U 0=leadFourier) :
    borelSource c U 2 = scalarFourier (1/6)*(leadFourier^2*leadFourier) := by
  norm_num [borelSource,Finset.sum_range_succ,borelFold,borelConvolution,hc,h0,scalarFourier_mul,scalarFourier_one]
  rw [if_pos (by decide : Odd (3:ℕ))]
  calc
    _ = (scalarFourier (1/3)*scalarFourier (1/2))*(leadFourier^2*leadFourier) := by ring
    _ = _ := by rw [scalarFourier_mul];norm_num

set_option maxHeartbeats 1600000 in
theorem borelSource_degree_three (c : ℕ→ℂ) (U : ℕ→Fourier) (h1 : U 1=0) : borelSource c U 3=0 := by
  norm_num [borelSource,Finset.sum_range_succ,borelFold,borelConvolution,h1,show Odd (3:ℕ) by decide,show ¬Odd (4:ℕ) by decide]

theorem constructedBorel_central_all (c : ℕ→ℂ) (hc : c 3=1/3) (m : ℕ) :
    borelSource c (constructedBorel c) (m+2) 1=constructedBorel c m 1 := by
  by_cases hm : 2≤m
  · exact constructedBorel_central_tail c hc m hm
  · interval_cases m
    · rw [borelSource_degree_two c hc _ (constructedBorel_zero c),constructedBorel_zero,scalarFourier_apply_mul,leadFourier_sq_central]
      · ring
      · change central leadAmplitude (-1)= -central leadAmplitude 1
        rw [central_apply_neg_one,central_apply_one]
      · exact central_apply_other _ 3 (by decide) (by decide)
    · rw [borelSource_degree_three _ _ (constructedBorel_one c),constructedBorel_one]

/-- The actual normalized all-degree Borel recurrence has a solution for every
odd formal nonlinear source with cubic coefficient 1/3. This is constructive
formal existence, not the analytic convergence of the sequence. -/
theorem actual_normalized_borel_exists (c : ℕ→ℂ) (hc : c 3=1/3) :
    NormalizedBorel c (constructedBorel c) := by
  refine ⟨constructedBorel_zero c,constructedBorel_one c,?_,?_⟩
  · intro m n
    have h := congrArg (fun p : Fourier=>p n) (constructedBorel_odd c m)
    change reflection (constructedBorel c m) n = -constructedBorel c m n at h
    rw [reflection_apply] at h
    exact h
  · intro m hm n
    by_cases h1 : n=1
    · subst n
      norm_num
      exact (constructedBorel_central_all c hc (m-2)).symm.trans (by rw [show m-2+2=m by omega])
    · by_cases h2 : n= -1
      · subst n
        have h := constructedBorel_central_all c hc (m-2)
        rw [show m-2+2=m by omega] at h
        have ho := constructedBorel_odd c (m-2)
        have hs := borelSource_odd c (constructedBorel c) (constructedBorel_odd c) m
        have he := congrArg (fun p : Fourier=>p 1) ho
        have hf := congrArg (fun p : Fourier=>p 1) hs
        change reflection (constructedBorel c (m-2)) 1 = -constructedBorel c (m-2) 1 at he
        change reflection (borelSource c (constructedBorel c) m) 1 = -borelSource c (constructedBorel c) m 1 at hf
        rw [reflection_apply] at he hf
        norm_num
        rw [he,hf,h]
      · exact constructedBorel_noncentral c m hm n h1 h2

theorem actual_normalized_borel_exists_unique (c : ℕ→ℂ) (hc : c 3=1/3) :
    ∃! U : ℕ→Fourier, NormalizedBorel c U := by
  refine ⟨constructedBorel c,actual_normalized_borel_exists c hc,?_⟩
  intro U hU
  exact actual_normalized_borel_unique c hc U (constructedBorel c) hU (actual_normalized_borel_exists c hc)

end KGActual

#print axioms KGActual.coefficientStep_central
#print axioms KGActual.actual_normalized_borel_exists
#print axioms KGActual.actual_normalized_borel_exists_unique
