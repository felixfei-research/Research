import CDBipComplexIndependent
import CDBipQubitInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

theorem spinor_from_ratio (r : ℂ) :
    ∃ p : ℝ×ℝ×ℝ, p∈omega ∧ spinA p.2.2≠0 ∧ spinB p.1 p.2.1 p.2.2=r*spinA p.2.2 := by
  let a : ℝ := Real.sqrt (1+Complex.normSq r)⁻¹
  have hpos : 0 < 1+Complex.normSq r := by linarith [Complex.normSq_nonneg r]
  have ha : 0<a := Real.sqrt_pos.mpr (inv_pos.mpr hpos)
  have hsq : a^2=(1+Complex.normSq r)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hpos.le)
  let u : ℂ := (a:ℂ)
  let v : ℂ := r*u
  have hU : normSq u=a^2 := by rw [show u=(a:ℂ) by rfl,normSq_ofReal,pow_two]
  have hV : normSq v=normSq r*a^2 := by rw [show v=r*u by rfl,map_mul,hU]
  have ht : normSq u+normSq v=1 := by rw [hU,hV,hsq]; field_simp
  let p := fromSpin u v
  obtain ⟨hP,hA,hB,hC⟩ := fromSpin_actual u v ht
  have hu : spinA p.2.2=u := by
    unfold spinA
    rw [hA,hU,Real.sqrt_sq_eq_abs,abs_of_pos ha]
  have hu0 : u≠0 := by
    change (a:ℂ)≠0
    exact_mod_cast ha.ne'
  have ha0 : blochA p.2.2≠0 := by rw [hA,hU];exact pow_ne_zero _ ha.ne'
  have hstar : star u=u := by simp [u]
  refine ⟨p,hP,(hu ▸ hu0),?_⟩
  rw [spinB,if_neg ha0,hC,hu,hstar, mul_div_cancel_right₀ v hu0]

theorem spinor_power_of_ratio (u v r : ℂ) (h : v=r*u) (k : Fin 5) :
    binomialPower u v k.val = u^4*r^k.val := by
  have hk : k.val≤4 := by have := k.isLt; omega
  rw [binomialPower,h,mul_pow]
  calc
    _ = u^(4-k.val)*u^k.val*r^k.val := by ring
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hk]

theorem entryCoeff_independent : LinearIndependent ℂ
    (fun p : Fin 5 × Fin 5=>entryCoeff p.1 p.2) := by
  apply linearIndependent_iff'.mpr
  intro S g hsum k hk
  classical
  let c := fun i : Fin 5×Fin 5=>if i∈S then g i else 0
  have bridge : ∑ i, c i • entryCoeff i.1 i.2 = 0 := by
    simp only [c,ite_smul,zero_smul,Finset.sum_ite_mem,Finset.univ_inter,hsum]
  have hc (r : ℂ) : ∑ i : Fin 5×Fin 5, c i*r^i.1.val*(star r)^i.2.val=0 := by
    obtain ⟨p,hp,hu,hRatio⟩ := spinor_from_ratio r
    let u := spinA p.2.2
    let v := spinB p.1 p.2.1 p.2.2
    have Hv : v=r*u := hRatio
    let m := featXYZ p
    have hE (i : Fin 5×Fin 5) : pairCLin m (entryCoeff i.1 i.2) =
        (u^4*star (u^4))*(r^i.1.val*(star r)^i.2.val) := by
      change pairC (entryCoeff i.1 i.2) (feat p.1 p.2.1 p.2.2)=_
      rw [entryCoeff_eval p.1 p.2.1 p.2.2 hp]
      change binomialPower u v i.1.val * star (binomialPower u v i.2.val)=_
      rw [spinor_power_of_ratio _ _ _ Hv,spinor_power_of_ratio _ _ _ Hv,star_mul,star_pow]
      ring
    have h0 := congrArg (pairCLin m) bridge
    simp only [map_sum,map_smul,smul_eq_mul,map_zero,hE] at h0
    have hReassoc : (u^4*star (u^4))*(∑ i : Fin 5×Fin 5,c i*r^i.1.val*(star r)^i.2.val)=0 := by
      rw [Finset.mul_sum,←h0]
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact (mul_eq_zero.mp hReassoc).resolve_left (mul_ne_zero (pow_ne_zero _ hu) (by simpa using pow_ne_zero 4 hu))
  have hz := congrFun (complex_bivariate_independence c hc) k
  simpa [c,hk] using hz

theorem entryCoeff_span : Submodule.span ℂ
    (Set.range (fun p : Fin 5×Fin 5=>entryCoeff p.1 p.2)) = ⊤ := by
  apply entryCoeff_independent.span_eq_top_of_card_eq_finrank
  rw [Fintype.card_prod,Module.finrank_pi]
  norm_num

theorem matrix_moment_injective : Function.Injective massMatrix := by
  intro a b hab
  have eqs (i : Fin 5×Fin 5) :
      pairCLin a (entryCoeff i.1 i.2)=pairCLin b (entryCoeff i.1 i.2) :=
    congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ=>M i.1 i.2) hab
  have hMaps : pairCLin a=pairCLin b := by
    have hIn : Set.range (fun p : Fin 5×Fin 5=>entryCoeff p.1 p.2) ⊆
        LinearMap.ker (pairCLin a-pairCLin b) := by
      rintro - ⟨i,rfl⟩
      change entryCoeff i.1 i.2∈LinearMap.ker (pairCLin a-pairCLin b)
      rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
      exact eqs i
    have hh := Submodule.span_le.mpr hIn
    rw [entryCoeff_span,top_le_iff] at hh
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hh)
  ext i
  have h := DFunLike.congr_fun hMaps (Pi.single i (1:ℂ))
  have hx : (a i:ℂ)=(b i:ℂ) := by simpa [pairCLin,pairC,Pi.single_apply] using h
  exact_mod_cast hx

#print axioms matrix_moment_injective
end CDBipartite
