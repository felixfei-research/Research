import XuPhysicalExponent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set Filter Topology
open scoped BigOperators
namespace XuSchwarz
variable {N : ℕ}

noncomputable def velocityBump (v : Walkers N) (r : Fin N) (t : ℝ) : Walkers N :=
  fun i=>v i+(if i=r then t else 0)

theorem velocity_gap_bump (v : Walkers N) (p : AscPair N) (r : Fin N) (t : ℝ) :
    velocityBump v r t p.2-velocityBump v r t p.1 = v p.2-v p.1+t*incidence p r := by
  have h (j : Fin N) : (if j=r then t else 0) = t*(if r=j then 1 else 0) := by
    by_cases hj : j=r
    · subst j; simp
    · simp [hj,Ne.symm hj]
  unfold velocityBump incidence
  rw [h p.1,h p.2]
  ring

noncomputable def velocityLogSum (H : ℝ→ℝ) (x v : Walkers N) (r : Fin N) (t : ℝ) : ℝ :=
  ∑ p∈ascPairs N,Real.log (pairHarmonicTwo H (x p.2-x p.1) (v p.2-v p.1+t*incidence p r))

noncomputable def velocityFirstSum (H : ℝ→ℝ) (x v : Walkers N) (r : Fin N) (t : ℝ) : ℝ :=
  ∑ p∈ascPairs N,incidence p r*scalarLogV H (x p.2-x p.1) (v p.2-v p.1+t*incidence p r)

noncomputable def velocitySecondSum (H : ℝ→ℝ) (x v : Walkers N) (r : Fin N) (t : ℝ) : ℝ :=
  ∑ p∈ascPairs N,(incidence p r)^2*scalarLogVV H (x p.2-x p.1) (v p.2-v p.1+t*incidence p r)

theorem velocity_product_exp {H : ℝ→ℝ} (hH : ∀ u,0<H u) (h : ℝ×ℝ→ℝ)
    (hExact : ∀ a u,0<a→h (a,u)=pairHarmonicTwo H a u) (x v : Walkers N) (hx : StrictMono x)
    (r : Fin N) (t : ℝ) :
    thirdProduct h x (velocityBump v r t)=Real.exp (velocityLogSum H x v r t) := by
  unfold thirdProduct velocityLogSum
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  have ha : 0<x p.2-x p.1 := sub_pos.mpr (hx ((Finset.mem_filter.mp hp).2))
  rw [velocity_gap_bump,hExact _ _ ha,Real.exp_log]
  unfold pairHarmonicTwo pairHarmonic
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (hH _)

theorem velocity_log_first {H : ℝ→ℝ} (x v : Walkers N) (hx : StrictMono x) (r : Fin N)
    (hJet : ∀ a>0,∀ u,DifferentiableAt ℝ (fun b=>Real.log (pairHarmonicTwo H a b)) u)
    (t : ℝ) :
    HasDerivAt (velocityLogSum H x v r) (velocityFirstSum H x v r t) t := by
  unfold velocityLogSum velocityFirstSum
  apply HasDerivAt.fun_sum
  intro p hp
  have ha : 0<x p.2-x p.1 := sub_pos.mpr (hx ((Finset.mem_filter.mp hp).2))
  have hh := ((hasDerivAt_id t).mul_const (incidence p r)).const_add (v p.2-v p.1)
  convert ((hJet _ ha _).hasDerivAt.comp t hh) using 1
  unfold scalarLogV
  simp [mul_comm]

theorem velocity_log_second {H : ℝ→ℝ} (x v : Walkers N) (hx : StrictMono x) (r : Fin N)
    (hJet : ∀ a>0,∀ u,DifferentiableAt ℝ (scalarLogV H a) u)
    (t : ℝ) :
    HasDerivAt (velocityFirstSum H x v r) (velocitySecondSum H x v r t) t := by
  unfold velocityFirstSum velocitySecondSum
  apply HasDerivAt.fun_sum
  intro p hp
  have ha : 0<x p.2-x p.1 := sub_pos.mpr (hx ((Finset.mem_filter.mp hp).2))
  have hh := ((hasDerivAt_id t).mul_const (incidence p r)).const_add (v p.2-v p.1)
  convert (((hJet _ ha _).hasDerivAt.comp t hh).const_mul (incidence p r)) using 1
  unfold scalarLogVV
  simp only [id_eq,one_mul]
  ring

theorem actual_velocity_product_second {H : ℝ→ℝ} (hH : ∀ u,0<H u) (h : ℝ×ℝ→ℝ)
    (hExact : ∀ a u,0<a→h (a,u)=pairHarmonicTwo H a u)
    (x v : Walkers N) (hx : StrictMono x) (r : Fin N)
    (hJet : ∀ a>0,∀ u,DifferentiableAt ℝ (fun b=>Real.log (pairHarmonicTwo H a b)) u)
    (hJet₂ : ∀ a>0,∀ u,DifferentiableAt ℝ (scalarLogV H a) u)
    (t : ℝ) :
    HasDerivAt (deriv fun s=>thirdProduct h x (velocityBump v r s))
      (thirdProduct h x (velocityBump v r t)*
        ((velocityFirstSum H x v r t)^2+velocitySecondSum H x v r t)) t := by
  have hF : (fun s=>thirdProduct h x (velocityBump v r s))=
      (fun s=>Real.exp (velocityLogSum H x v r s)) :=
    funext (velocity_product_exp hH h hExact x v hx r)
  have hFirst (s : ℝ) :
      HasDerivAt (fun t=>Real.exp (velocityLogSum H x v r t))
        (Real.exp (velocityLogSum H x v r s)*velocityFirstSum H x v r s) s := by
    simpa [mul_comm] using (velocity_log_first x v hx r hJet s).exp
  rw [hF,show deriv (fun s=>Real.exp (velocityLogSum H x v r s))=
    (fun s=>Real.exp (velocityLogSum H x v r s)*velocityFirstSum H x v r s)
    from funext fun s=>(hFirst s).deriv,velocity_product_exp hH h hExact x v hx r]
  convert (hFirst t).mul (velocity_log_second x v hx r hJet₂ t) using 1
  ring

theorem actual_position_product_direction {H : ℝ→ℝ} (hH : ∀ u,0<H u) (h : ℝ×ℝ→ℝ)
    (hExact : ∀ a u,0<a→h (a,u)=pairHarmonicTwo H a u)
    (x v : Walkers N) (hx : StrictMono x)
    (hJet : ∀ a>0,∀ u,DifferentiableAt ℝ (fun b=>Real.log (pairHarmonicTwo H b u)) a) :
    HasDerivAt (fun t : ℝ=>thirdProduct h (fun i=>x i+t*v i) v)
      (thirdProduct h x v*(∑ p∈ascPairs N,(v p.2-v p.1)*scalarLogA H (x p.2-x p.1) (v p.2-v p.1))) 0 := by
  let L := fun t : ℝ=>∑ p∈ascPairs N,Real.log
    (pairHarmonicTwo H (x p.2-x p.1+t*(v p.2-v p.1)) (v p.2-v p.1))
  have hP : ∀ᶠ t : ℝ in 𝓝 0,∀ p∈ascPairs N,0<x p.2-x p.1+t*(v p.2-v p.1) := by
    rw [eventually_all_finset]
    intro p hp
    have hc : Continuous fun t : ℝ=>x p.2-x p.1+t*(v p.2-v p.1) := by fun_prop
    exact (hc.continuousAt (x:=(0:ℝ))).tendsto
      (Ioi_mem_nhds (show 0<x p.2-x p.1+0*(v p.2-v p.1) by
        simpa using sub_pos.mpr (hx ((Finset.mem_filter.mp hp).2))))

  have hEq : (fun t=>Real.exp (L t)) =ᶠ[𝓝 0] (fun t=>thirdProduct h (fun i=>x i+t*v i) v) := by
    filter_upwards [hP] with t ht
    unfold L thirdProduct
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    have ga : (x p.2+t*v p.2)-(x p.1+t*v p.1)=x p.2-x p.1+t*(v p.2-v p.1) := by ring
    rw [ga,hExact _ _ (ht _ hp),Real.exp_log]
    unfold pairHarmonicTwo pairHarmonic
    exact mul_pos (Real.rpow_pos_of_pos (by have := ht p hp; positivity) _) (hH _)
  have hL : HasDerivAt L (∑ p∈ascPairs N,(v p.2-v p.1)*scalarLogA H (x p.2-x p.1) (v p.2-v p.1)) 0 := by
    unfold L
    apply HasDerivAt.fun_sum
    intro p hp
    have hp0 : 0<x p.2-x p.1 := sub_pos.mpr (hx ((Finset.mem_filter.mp hp).2))
    have hd := ((hasDerivAt_id (0:ℝ)).mul_const (v p.2-v p.1)).const_add (x p.2-x p.1)
    have H₁ := (hJet _ hp0 (v p.2-v p.1)).hasDerivAt.comp_of_eq 0 hd (by simp)
    simpa [scalarLogA,mul_comm] using H₁
  have ht := hL.exp.congr_of_eventuallyEq hEq.symm
  have ht₀ := hEq.eq_of_nhds
  have ht₀' : Real.exp (L 0)=thirdProduct h x v := by simpa using ht₀
  simpa [ht₀',mul_comm] using ht


theorem physical_generator_is_actual_derivatives {H : ℝ→ℝ} (hH : ∀ u,0<H u) (h : ℝ×ℝ→ℝ)
    (hExact : ∀ a u,0<a→h (a,u)=pairHarmonicTwo H a u)
    (x v : Walkers N) (hx : StrictMono x)
    (hAJet : ∀ a>0,∀ u,DifferentiableAt ℝ (fun b=>Real.log (pairHarmonicTwo H b u)) a)
    (hVJet : ∀ a>0,∀ u,DifferentiableAt ℝ (fun b=>Real.log (pairHarmonicTwo H a b)) u)
    (hVVJet : ∀ a>0,∀ u,DifferentiableAt ℝ (scalarLogV H a) u) :
    actualPhysicalGenerator h H x v =
      deriv (fun t : ℝ=>thirdProduct h (fun i=>x i+t*v i) v) 0+
        (1/2:ℝ)*(∑ r : Fin N, deriv (deriv fun t=>thirdProduct h x (velocityBump v r t)) 0) := by
  rw [(actual_position_product_direction hH h hExact x v hx hAJet).deriv]
  simp_rw [(actual_velocity_product_second hH h hExact x v hx _ hVJet hVVJet 0).deriv]
  have h0 (r : Fin N) : velocityBump v r 0=v := by funext i; unfold velocityBump; split_ifs <;> simp
  simp_rw [h0,velocityFirstSum,velocitySecondSum,zero_mul,add_zero,←Finset.mul_sum]
  have hP : (∑ i : Fin N,v i*(∑ p∈ascPairs N,incidence p i*scalarLogA H (x p.2-x p.1) (v p.2-v p.1)))=
      ∑ p∈ascPairs N,(v p.2-v p.1)*scalarLogA H (x p.2-x p.1) (v p.2-v p.1) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [←mul_assoc,←Finset.sum_mul,incidence_velocity_sum]
  unfold actualPhysicalGenerator logProductGenerator
  rw [hP]
  ring


end XuSchwarz
