import CircumradiusCriticalDirichletNecessity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Convex

universe u
namespace Circumradius
open Set Filter Metric
open scoped BigOperators InnerProductSpace
noncomputable section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem positive_short_balance_for_minimal_ball
    (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (b : E)
    (hMin : ∀ d,enclosingRadiusAt K b≤enclosingRadiusAt K d) :
    ∃ (ι : Type u) (hι : Fintype ι) (a : ι→ℝ) (v : ι→E),
      @Fintype.card ι hι ≤ Module.finrank ℝ E + 1 ∧
      (∀ i,0<a i) ∧ (∑ i,a i=1) ∧
      (∀ i,v i∈K ∧ ‖v i-b‖=enclosingRadiusAt K b) ∧ (∑ i,a i • v i=b) := by
  classical
  let S := circContact K b
  have hS : IsCompact S := by
    apply IsCompact.image _ (continuous_id.sub continuous_const)
    exact hK.inter_right (isClosed_eq ((continuous_id.sub continuous_const).norm) continuous_const)
  have hSN : S.Nonempty := by
    obtain ⟨x,hx,he⟩ := enclosingRadiusAt_achieved K hK hN b
    exact ⟨x-b,x,⟨hx,he.symm⟩,rfl⟩
  have hC := (compact_caratheodory_hull S hS hSN).isClosed
  have hB := circumcenter_balanced_contacts K hK hN b hMin
  rw [hC.closure_eq] at hB
  obtain ⟨ι,hi,w,a,hw,hInd,ha,ha1,hv0⟩ := eq_pos_convex_span_of_mem_convexHull hB
  letI : Fintype ι := hi
  have hc := hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hx (i : ι) : ∃ x∈K,‖x-b‖=enclosingRadiusAt K b ∧ x-b=w i := by
    obtain ⟨x,hx,he⟩ := hw (mem_range_self i)
    exact ⟨x,hx.1,hx.2,he⟩
  choose v hv hr hEq using hx
  have he (i : ι) : v i=b+w i := by rw [← hEq i,add_sub_cancel]
  refine ⟨ι,hi,a,v,hc,ha,ha1,fun i=>⟨hv i,hr i⟩,?_⟩
  simp_rw [he,smul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_smul,ha1,hv0,one_smul,add_zero]

theorem balanced_contact_double_energy {ι : Type*} [Fintype ι] (a : ι→ℝ) (v : ι→E)
    (b : E) (R : ℝ) (h1 : ∑ i,a i=1) (hb : ∑ i,a i • v i=b)
    (hR : ∀ i,‖v i-b‖=R) :
    ∑ i,∑ j,a i*a j*‖v i-v j‖^2 = 2*R^2 := by
  have he (i : ι) : ∑ j,a i*a j*‖v i-v j‖^2 = a i*(2*R^2) := by
    simp_rw [mul_assoc (a i) _ _,← Finset.mul_sum,norm_sub_rev (v i)]
    rw [centered_weighted_distance_sq a v b (v i) R h1 hb hR,hR]
    ring
  simp_rw [he,← Finset.sum_mul,h1,one_mul]

def simplexSide {ι : Type*} (v : ι→E) (D : ℝ) : Prop :=
  ∀ i j, i≠j → ‖v i-v j‖=D

theorem contact_pair_deficit_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι→ℝ) (v : ι→E) (b : E) (R D : ℝ)
    (h1 : ∑ i,a i=1) (hb : ∑ i,a i • v i=b) (hR : ∀ i,‖v i-b‖=R) :
    (∑ i,∑ j, a i*a j*(if i=j then 0 else D^2-‖v i-v j‖^2)) =
      D^2*(1-∑ i,a i^2)-2*R^2 := by
  have he (i j : ι) : a i*a j*(if i=j then 0 else D^2-‖v i-v j‖^2) =
      (a i*a j*D^2-(if i=j then a i^2*D^2 else 0))-a i*a j*‖v i-v j‖^2 := by
    split_ifs with h
    · subst j; simp; ring
    · simp; ring
  simp_rw [he,Finset.sum_sub_distrib]
  have Dg (i : ι) : ∑ j, (if i=j then a i^2*D^2 else 0)=a i^2*D^2 := by
    simp [Finset.sum_ite_eq]
  have U (i : ι) : ∑ j,a i*a j*D^2=a i*D^2 := by
    simp_rw [mul_assoc (a i) _ _,← Finset.mul_sum,← Finset.sum_mul,h1,one_mul]
  simp only [Dg,U,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [h1,balanced_contact_double_energy a v b R h1 hb hR]
  ring

theorem weighted_contact_jung_with_rigidity {ι : Type*} [Fintype ι]
    (a : ι→ℝ) (v : ι→E) (b : E) (R D : ℝ) (n : ℕ)
    (hD : 0<D) (ha : ∀ i,0<a i) (h1 : ∑ i,a i=1)
    (hb : ∑ i,a i • v i=b) (hR : ∀ i,‖v i-b‖=R)
    (hd : ∀ i j,‖v i-v j‖≤D) (hc : Fintype.card ι≤n+1) :
    2*R^2 ≤ D^2*(n:ℝ)/((n:ℝ)+1) ∧
      (2*R^2 = D^2*(n:ℝ)/((n:ℝ)+1) → Fintype.card ι=n+1 ∧ simplexSide v D) := by
  classical
  let A := ∑ i,a i^2
  have hC : 1 ≤ (Fintype.card ι : ℝ)*A := by
    have h := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a)
    simpa [h1,A] using h
  have hA : 0<A := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hC) (Nat.cast_nonneg _)
  have hCard : (Fintype.card ι : ℝ)≤(n:ℝ)+1 := by exact_mod_cast hc
  have hN : 0<(n:ℝ)+1 := by positivity
  have hminA : 1/((n:ℝ)+1)≤A :=
    (div_le_iff₀ hN).mpr (hC.trans (by nlinarith only [mul_le_mul_of_nonneg_right hCard hA.le]))
  let g := fun i j=>a i*a j*(if i=j then 0 else D^2-‖v i-v j‖^2)
  have hg (i j : ι) : 0≤g i j := by
    apply mul_nonneg (mul_nonneg (ha i).le (ha j).le)
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hD.le).mpr (hd i j))
  have hEq : ∑ i,∑ j,g i j = D^2*(1-A)-2*R^2 :=
    contact_pair_deficit_sum a v b R D h1 hb hR
  have hgSum : 0≤∑ i,∑ j,g i j := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hg i j))
  rw [hEq] at hgSum
  have hVal : D^2*(1-1/((n:ℝ)+1))=D^2*(n:ℝ)/((n:ℝ)+1) := by
    field_simp [ne_of_gt hN]; ring
  have hEnd := mul_le_mul_of_nonneg_left (sub_le_sub_left hminA 1) (sq_nonneg D)
  rw [hVal] at hEnd
  constructor
  · linarith only [hgSum,hEnd]
  intro hEquality
  have hAeq : A=1/((n:ℝ)+1) := by
    apply le_antisymm _ hminA
    by_contra! h
    have hh := mul_lt_mul_of_pos_left (sub_lt_sub_left h 1) (sq_pos_of_pos hD)
    rw [hVal,← hEquality] at hh
    linarith only [hh,hgSum]
  have hceq : Fintype.card ι=n+1 := by
    have hh : (n:ℝ)+1 ≤ (Fintype.card ι : ℝ) := by
      rw [hAeq, mul_one_div] at hC
      simpa using (le_div_iff₀ hN).mp hC
    exact_mod_cast (le_antisymm hCard hh)
  refine ⟨hceq,?_⟩
  intro i j hij
  have hzero : ∑ i,∑ j,g i j=0 := by
    rw [hEq,hAeq,hVal,← hEquality,sub_self]
  have h0 : g i j=0 := by
    have hleJ := Finset.single_le_sum (fun q (_:q∈Finset.univ)=>hg i q) (Finset.mem_univ j)
    have hleI := Finset.single_le_sum (fun p (_:p∈Finset.univ)=>Finset.sum_nonneg
      (fun q (_:q∈Finset.univ)=>hg p q)) (Finset.mem_univ i)
    exact le_antisymm ((hleJ.trans hleI).trans_eq hzero) (hg i j)
  have hDiff : D^2-‖v i-v j‖^2=0 := by
    exact (mul_eq_zero.mp (by simpa [g,hij] using h0)).resolve_left
      (ne_of_gt (mul_pos (ha i) (ha j)))
  have hNorm := (sq_eq_sq₀ (norm_nonneg _) hD.le).mp (by linarith only [hDiff])
  exact hNorm

end
end Circumradius

namespace Circumradius
open Set Metric
open scoped BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem centered_weighted_distance_sq_general {ι : Type*} [Fintype ι]
    (a : ι→ℝ) (v : ι→E) (b x : E)
    (h1 : ∑ i,a i=1) (hb : ∑ i,a i • v i=b) :
    ∑ i,a i*‖v i-x‖^2=(∑ i,a i*‖v i-b‖^2)+‖x-b‖^2 := by
  classical
  have hb0 : ∑ i,a i • (v i-b)=0 := by
    simp_rw [smul_sub,Finset.sum_sub_distrib]
    rw [hb,← Finset.sum_smul,h1,one_smul,sub_self]
  have he (i : ι) : ‖v i-x‖^2=‖v i-b‖^2-2*⟪v i-b,x-b⟫_ℝ+‖x-b‖^2 := by
    rw [show v i-x=(v i-b)-(x-b) by abel,norm_sub_sq_real]
  have hint : ∑ i,a i*⟪v i-b,x-b⟫_ℝ=0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner,hb0]
    simp
  simp_rw [he,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (a _) 2,← Finset.mul_sum]
  rw [hint,mul_zero,sub_zero,← Finset.sum_mul,h1,one_mul]

theorem full_regular_simplex_enclosing_lower
    (n : ℕ) (D : ℝ) (v : Fin (n+1)→E) (hside : simplexSide v D)
    (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (hV : ∀ i,v i∈K) (x : E) :
    D^2*(n:ℝ)/((n:ℝ)+1) ≤ 2*(enclosingRadiusAt K x)^2 := by
  classical
  let c : ℝ := ((n:ℝ)+1)⁻¹
  let a := fun _ : Fin (n+1)=>c
  let b := ∑ i,a i • v i
  have hc0 : 0<c := by dsimp [c]; positivity
  have hS : ∑ i,a i=1 := by
    simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,c]
    exact mul_inv_cancel₀ (by positivity)
  let Q := ∑ i,a i*‖v i-b‖^2
  have hMean (i : Fin (n+1)) : Q+‖v i-b‖^2 = D^2*(n:ℝ)/((n:ℝ)+1) := by
    rw [← centered_weighted_distance_sq_general a v b (v i) hS rfl]
    have he (j : Fin (n+1)) : a j*‖v j-v i‖^2 = if i=j then 0 else c*D^2 := by
      split_ifs with h
      · subst j; simp
      · rw [hside j i (fun he=>h he.symm)]
    simp_rw [he]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    rw [if_pos rfl,add_zero]
    have H (j : Fin (n+1)) (hj : j∈(Finset.univ : Finset (Fin (n+1))).erase i) :
        (if i=j then 0 else c*D^2)=c*D^2 := if_neg (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_congr rfl H]
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
      Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
    simp only [c,div_eq_mul_inv]
    ring
  have hQ : 2*Q=D^2*(n:ℝ)/((n:ℝ)+1) := by
    have HH := Finset.sum_congr (s₁:=Finset.univ) rfl
      (fun i _=>congrArg (fun z=>a i*z) (hMean i))
    simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hS,one_mul] at HH
    linarith only [HH]
  let R := enclosingRadiusAt K x
  have hRV (i : Fin (n+1)) : ‖v i-x‖^2≤R^2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (enclosingRadiusAt_upper K hK hN x (v i) (hV i)))).mpr
      (enclosingRadiusAt_upper K hK hN x (v i) (hV i))
  have H := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>mul_le_mul_of_nonneg_left (hRV i) hc0.le)
  rw [centered_weighted_distance_sq_general a v b x hS rfl,← Finset.sum_mul,hS,one_mul] at H
  rw [← hQ]
  nlinarith only [H,sq_nonneg ‖x-b‖]

theorem compact_diameter_jung_and_regular_simplex_iff [Nontrivial E]
    (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (hD : 0<Metric.diam K) (b : E)
    (hb : ∀ d,enclosingRadiusAt K b≤enclosingRadiusAt K d) :
    let n := Module.finrank ℝ E
    let R := enclosingRadiusAt K b
    let D := Metric.diam K
    (2*R^2 ≤ D^2*(n:ℝ)/((n:ℝ)+1)) ∧
      (2*R^2 = D^2*(n:ℝ)/((n:ℝ)+1) ↔
        ∃ v : Fin (n+1)→E, (∀ i,v i∈K) ∧ simplexSide v D) := by
  classical
  dsimp only
  obtain ⟨ι,hι,a,v,hCard,ha,h1,hv,hBalance⟩ := positive_short_balance_for_minimal_ball K hK hN b hb
  letI : Fintype ι := hι
  have H := weighted_contact_jung_with_rigidity a v b (enclosingRadiusAt K b) (Metric.diam K)
    (Module.finrank ℝ E) hD ha h1 hBalance (fun i=>(hv i).2)
    (fun i j=>by
      rw [← dist_eq_norm]
      exact dist_le_diam_of_mem hK.isBounded (hv i).1 (hv j).1) hCard
  refine ⟨H.1,?_⟩
  constructor
  · intro h
    obtain ⟨hc,hs⟩ := H.2 h
    let e : Fin (Module.finrank ℝ E+1) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
    exact ⟨v ∘ e,fun i=>(hv (e i)).1,fun i j hij=>hs _ _ (fun h=>hij (e.injective h))⟩
  · rintro ⟨w,hw,hs⟩
    exact le_antisymm H.1 (full_regular_simplex_enclosing_lower (Module.finrank ℝ E)
      (Metric.diam K) w hs K hK hN hw b)

end
end Circumradius

namespace Circumradius
open Set Metric
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

def diameterOptimalEigenvalue (n : ℕ) (D : ℝ) : ℝ :=
  ((n:ℝ)+1)/(2*(n:ℝ))*(Real.pi^2/D^2)

theorem largest_hessian_diameter_lower_and_simplex_iff
    (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hB : Bornology.IsBounded Ω)
    (hN : Ω.Nonempty) (hD : 0<Metric.diam Ω) :
    let n := Module.finrank ℝ E
    let D := Metric.diam Ω
    let μ := sSup (admissibleLargestHessianParameters Ω)
    diameterOptimalEigenvalue n D ≤ μ ∧
      (μ=diameterOptimalEigenvalue n D ↔
        ∃ v : Fin (n+1)→E, (∀ i,v i∈closure Ω) ∧ simplexSide v D) := by
  classical
  let n := Module.finrank ℝ E
  let D := Metric.diam Ω
  have hn : 0<(n:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℝ) (M:=E)
  obtain ⟨b,hb,hμ⟩ := largest_hessian_principal_eigenvalue_eq_circumradius Ω hΩ hC hB hN
  have hK := hB.isCompact_closure
  let R := enclosingRadiusAt (closure Ω) b
  have hR : 0<R := positive_circumradius Ω hΩ hK hN b
  have H := compact_diameter_jung_and_regular_simplex_iff (closure Ω) hK
    (hN.mono subset_closure) (by rwa [Metric.diam_closure]) b hb
  simp only [Metric.diam_closure] at H
  have hD' : 0<D := hD
  have hA : 0<2*(n:ℝ)*D^2 := by positivity
  have hQ : 0<4*R^2*((n:ℝ)+1) := by positivity
  have hpi : 0<Real.pi^2 := by positivity
  have h₁ : diameterOptimalEigenvalue n D = (Real.pi^2*((n:ℝ)+1))/(2*(n:ℝ)*D^2) := by
    unfold diameterOptimalEigenvalue
    field_simp [ne_of_gt hn,ne_of_gt hD']
  have h₂ : (Real.pi/(2*R))^2 = (Real.pi^2*((n:ℝ)+1))/(4*R^2*((n:ℝ)+1)) := by
    field_simp [ne_of_gt hR,ne_of_gt (by positivity : 0<(n:ℝ)+1)] <;> ring
  change diameterOptimalEigenvalue n D ≤ _ ∧
    (_=diameterOptimalEigenvalue n D ↔ ∃ v : Fin (n+1)→E, (∀ i,v i∈closure Ω) ∧ simplexSide v D)
  rw [hμ,h₁,h₂]
  have hJ : 2*R^2 ≤ D^2*(n:ℝ)/((n:ℝ)+1) := H.1
  have hgt : 0<(n:ℝ)+1 := by positivity
  have hNum : 0<Real.pi^2*((n:ℝ)+1) := mul_pos hpi hgt
  refine ⟨(div_le_div_iff_of_pos_left hNum hA hQ).mpr ?_,?_⟩
  · have h := (le_div_iff₀ hgt).mp hJ
    nlinarith only [h]
  · rw [← H.2]
    constructor
    · intro h
      have h := (div_eq_div_iff (ne_of_gt hQ) (ne_of_gt hA)).mp h
      have hh := mul_left_cancel₀ (ne_of_gt hNum) h
      apply (eq_div_iff (ne_of_gt hgt)).mpr
      nlinarith only [hh]
    · intro h
      have h := (eq_div_iff (ne_of_gt hgt)).mp h
      have he : 4*R^2*((n:ℝ)+1)=2*(n:ℝ)*D^2 := by nlinarith only [h]
      rw [he]

end
end Circumradius

namespace Circumradius
open Set Metric
open scoped BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem regular_simplex_of_side_exists (D : ℝ) (hD : 0<D) :
    ∃ v : Fin (Module.finrank ℝ E+1)→E,simplexSide v D := by
  classical
  let n := Module.finrank ℝ E
  let e := stdOrthonormalBasis ℝ E
  let U : E := ∑ i,e i
  let r := Real.sqrt ((n:ℝ)+1)
  let t := (1-r)/(n:ℝ)
  let p := t • U
  let c := D/Real.sqrt 2
  have hn : 0<(n:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℝ) (M:=E)
  have ht : (n:ℝ)*t^2-2*t=1 := by
    calc
      _ = ((1-r)^2-2*(1-r))/(n:ℝ) := by
        unfold t
        field_simp [ne_of_gt hn] <;> ring
      _ = (r^2-1)/(n:ℝ) := by congr 1; ring
      _ = 1 := by
        rw [show r^2=(n:ℝ)+1 from Real.sq_sqrt (by positivity),add_sub_cancel_right,
          div_self (ne_of_gt hn)]
  have hU (i : Fin n) : ⟪e i,U⟫_ℝ=1 := by
    unfold U
    rw [inner_sum]
    simp [orthonormal_iff_ite.mp e.orthonormal,Finset.sum_ite_eq]
  have hUN : ‖U‖^2=(n:ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      ⟪U,U⟫_ℝ = ∑ i,⟪e i,U⟫_ℝ := by rw [← sum_inner]
      _ = (n:ℝ) := by
        simp only [hU,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,n]
  have hNorm (i : Fin n) : ‖e i-p‖=Real.sqrt 2 := by
    have hs : ‖e i-p‖^2=2 := by
      rw [norm_sub_sq_real,e.orthonormal.norm_eq_one]
      have hInner : ⟪e i,p⟫_ℝ=t := by
        simp [p,real_inner_smul_right,hU]
      have hPN : ‖p‖^2=t^2*(n:ℝ) := by
        rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hUN]
      rw [hInner,hPN]
      nlinarith only [ht]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hs.trans (Real.sq_sqrt (by norm_num)).symm)
  have hPair (i j : Fin n) (h : i≠j) : ‖e i-e j‖=Real.sqrt 2 := by
    have hs : ‖e i-e j‖^2=2 := by
      rw [norm_sub_sq_real,e.orthonormal.norm_eq_one,e.orthonormal.norm_eq_one,
        e.orthonormal.inner_eq_zero h]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hs.trans (Real.sq_sqrt (by norm_num)).symm)
  have hc : 0<c := by dsimp [c]; positivity
  have hscale (x y : E) (h : ‖x-y‖=Real.sqrt 2) : ‖c • x-c • y‖=D := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc,h]
    exact div_mul_cancel₀ _ (ne_of_gt (by positivity))
  let v : Fin (n+1)→E := Fin.cases (c • p) (fun i=>c • e i)
  refine ⟨v,?_⟩
  intro i
  refine Fin.cases ?_ (fun i=>?_) i
  · intro j
    refine Fin.cases ?_ (fun j=>?_) j
    · intro hh; exact (hh rfl).elim
    · intro _
      change ‖c • p-c • e j‖=D
      exact hscale _ _ (by rw [norm_sub_rev,hNorm])
  · intro j
    refine Fin.cases ?_ (fun j=>?_) j
    · intro _
      exact hscale _ _ (hNorm i)
    · intro hij
      exact hscale _ _ (hPair i j (fun he=>hij (congrArg Fin.succ he)))

theorem equidistant_simplex_affineIndependent {ι : Type*} (v : ι→E) (D : ℝ)
    (hD : 0<D) (hside : simplexSide v D) : AffineIndependent ℝ v := by
  classical
  rw [affineIndependent_iff]
  intro s a h1 h0 i hi
  let K := ∑ j ∈ s,a j*‖v j‖^2
  have hrow (l : ι) (hl : l∈s) : K= -a l*D^2 := by
    have hInner : ∑ j ∈ s,a j*⟪v j,v l⟫_ℝ=0 := by
      simp_rw [← real_inner_smul_left]
      rw [← sum_inner,h0]
      simp
    have hA : ∑ j ∈ s,a j*‖v j-v l‖^2=K := by
      simp_rw [norm_sub_sq_real,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        mul_left_comm (a _) 2,← Finset.mul_sum]
      rw [hInner,mul_zero,sub_zero,← Finset.sum_mul,h1,zero_mul,add_zero]
    have he (j : ι) : a j*‖v j-v l‖^2 = (a j-(if j=l then a j else 0))*D^2 := by
      split_ifs with h
      · subst j
        simp
      · rw [hside _ _ h]
        simp
    rw [← hA]
    simp_rw [he,← Finset.sum_mul,Finset.sum_sub_distrib,h1]
    simp [hl]
  have hK : K=0 := by
    have hEq := Finset.sum_congr (s₁:=s) rfl hrow
    simp_rw [Finset.sum_const,← Finset.sum_mul,Finset.sum_neg_distrib,h1,neg_zero,zero_mul] at hEq
    exact (mul_eq_zero.mp (by simpa only [nsmul_eq_mul] using hEq)).resolve_left
      (by exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩).ne')
  have hz := hrow i hi
  rw [hK] at hz
  exact neg_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right (pow_ne_zero _ (ne_of_gt hD)))

theorem full_regular_simplex_interior_realizes_diameter_minimum
    (D : ℝ) (hD : 0<D) :
    ∃ Ω : Set E, IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      Metric.diam Ω=D ∧
      sSup (admissibleLargestHessianParameters Ω)=diameterOptimalEigenvalue (Module.finrank ℝ E) D := by
  classical
  let n := Module.finrank ℝ E
  obtain ⟨v,hv⟩ := regular_simplex_of_side_exists (E:=E) D hD
  have hA := equidistant_simplex_affineIndependent v D hD hv
  let K := convexHull ℝ (range v)
  let Ω := interior K
  have hK := compact_caratheodory_hull (range v) (finite_range v).isCompact (range_nonempty v)
  have hCK := convex_convexHull ℝ (range v)
  have hSp : affineSpan ℝ (range v)=⊤ :=
    hA.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (Fintype.card_fin _)
  have hN : Ω.Nonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hSp
  have hΩ : IsOpen Ω := isOpen_interior
  have hC : Convex ℝ Ω := hCK.interior
  have hB : Bornology.IsBounded Ω := hK.isBounded.subset interior_subset
  have hKO : closure Ω=K := (hCK.closure_interior_eq_closure_of_nonempty_interior hN).trans hK.isClosed.closure_eq
  have hD0 : Metric.diam (range v)=D := by
    have hb := (finite_range v).isCompact.isBounded
    refine le_antisymm (Metric.diam_le_of_forall_dist_le hD.le ?_) ?_
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      by_cases h : i=j
      · subst j; simpa using hD.le
      · rw [dist_eq_norm,hv i j h]
    · have hn : 0<n := Module.finrank_pos
      have hp : 1<n+1 := by omega
      let i : Fin (n+1) := 0
      let j : Fin (n+1) := ⟨1,hp⟩
      have hij : i≠j := by intro h; simpa [i,j] using congrArg Fin.val h
      rw [← hv i j hij,← dist_eq_norm]
      exact dist_le_diam_of_mem hb (mem_range_self i) (mem_range_self j)
  have hDΩ : Metric.diam Ω=D := by
    rw [← Metric.diam_closure Ω,hKO,show K=convexHull ℝ (range v) from rfl,
      convexHull_diam,hD0]
  refine ⟨Ω,hΩ,hC,hB,hN,hDΩ,?_⟩
  have H := largest_hessian_diameter_lower_and_simplex_iff Ω hΩ hC hB hN (hDΩ.symm ▸ hD)
  dsimp only at H
  rw [← hDΩ]
  exact H.2.mpr ⟨v,fun i=>by rw [hKO]; exact subset_convexHull ℝ _ (mem_range_self i),
    by rwa [hDΩ]⟩

end
end Circumradius

#print axioms Circumradius.largest_hessian_diameter_lower_and_simplex_iff
#print axioms Circumradius.full_regular_simplex_interior_realizes_diameter_minimum
