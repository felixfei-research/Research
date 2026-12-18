import XuPairGenerator
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
namespace XuSchwarz

abbrev Walkers (N : ℕ) := Fin N→ℝ

noncomputable def thirdProduct {N : ℕ} (h : ℝ × ℝ→ℝ) (x v : Walkers N) : ℝ :=
  ∏ p∈ascPairs N,h (x p.2-x p.1,v p.2-v p.1)

theorem lamperti_product_positive {N : ℕ} (h : ℝ×ℝ→ℝ) (x v : Walkers N) (hx : StrictMono x)
    (hh : ∀ a u,0<a→0<h (a,u)) : 0<thirdProduct h x v := by
  unfold thirdProduct
  apply Finset.prod_pos
  intro p hp
  exact hh _ _ (by have H := (Finset.mem_filter.mp hp).2; exact sub_pos.mpr (hx H))

theorem ascPairs_card {N : ℕ} : 2*(ascPairs N).card=N*(N-1) := by
  let U : Finset (AscPair N) := Finset.univ
  let D := U.filter (fun p=>p.1≠p.2)
  let Q := U.filter (fun p=>p.2<p.1)
  have hU : D=Finset.univ.offDiag := by ext p; simp [D,U,Finset.mem_offDiag]
  have hD : (ascPairs N)∪Q=D := by
    ext p
    simp [Q,D,U,ascPairs,lt_or_gt_of_ne]
  have hdis : Disjoint (ascPairs N) Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (lt_asymm ((Finset.mem_filter.mp hp).2)) ((Finset.mem_filter.mp hq).2)
  have hQ : Q.card=(ascPairs N).card := by
    symm
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      simpa [Q,U,ascPairs] using hp
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro a ha
      exact ⟨a.swap,by simpa [Q,U,ascPairs] using ha,Prod.swap_swap a⟩
  have h := Finset.card_union_of_disjoint hdis
  rw [hD,hQ,hU,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin] at h
  rw [Nat.mul_sub_left_distrib, mul_one, two_mul]
  exact h.symm

noncomputable def pairCountExponent (N : ℕ) : ℝ := (N:ℝ)*((N:ℝ)-1)/8

theorem pair_count_degree {N : ℕ} (hN : 0<N) :
    ((ascPairs N).card:ℝ)/4=pairCountExponent N := by
  have H := ascPairs_card (N:=N)
  have H' : (2:ℝ)*((ascPairs N).card:ℝ)=N*((N:ℝ)-1) := by
    have HH : (2:ℝ)*((ascPairs N).card:ℝ)=N*(((N-1:ℕ):ℝ)) := by exact_mod_cast H
    rwa [Nat.cast_sub (Nat.succ_le_of_lt hN),Nat.cast_one] at HH
  unfold pairCountExponent
  linarith

theorem product_lamperti_homogeneous {N : ℕ} (hN : 0<N) (h : ℝ×ℝ→ℝ)
    (x v : Walkers N) (τ : ℝ) (hτ : 0<τ)
    (hh : ∀ a u,h (τ^(3/2:ℝ)*a,τ^(1/2:ℝ)*u)=τ^(1/4:ℝ)*h (a,u)) :
    thirdProduct h (fun i=>τ^(3/2:ℝ)*x i) (fun i=>τ^(1/2:ℝ)*v i)=
      τ^(pairCountExponent N)*thirdProduct h x v := by
  unfold thirdProduct
  simp only [←mul_sub,hh,Finset.prod_mul_distrib,Finset.prod_const]
  rw [←Real.rpow_natCast,←Real.rpow_mul hτ.le]
  congr 2
  rw [←pair_count_degree hN]
  ring

theorem first_contact_velocity_nonpos {x v : ℝ→Walkers N} {t : ℝ}
    (ht : 0<t) {i j : Fin N} (hzero : x t j=x t i)
    (hbefore : ∀ s∈Set.Ioo 0 t,x s i<x s j)
    (hx : ∀ k,HasDerivAt (fun s=>x s k) (v t k-(3/2:ℝ)*x t k) t) :
    v t j-v t i≤0 := by
  let f : ℝ→ℝ := fun s=>x s j-x s i
  have hf : HasDerivAt f (v t j-v t i) t := by
    have HH := (hx j).sub (hx i)
    convert HH using 1
    rw [hzero]; ring
  have hh : Tendsto (slope f t) (𝓝[<] t) (𝓝 (v t j-v t i)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (notMem_Iio_self)).1 hf.hasDerivWithinAt
  refine le_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin (a:=t) (s:=Iio t),
    (nhdsWithin_le_nhds : 𝓝[<] t≤𝓝 t) (Ioi_mem_nhds ht)] with s hst hs
  have hp : 0<f s := sub_pos.mpr (hbefore s ⟨hs,hst⟩)
  have hft : f t=0 := sub_eq_zero.mpr hzero
  rw [slope_def_field, hft, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hst.le)

theorem boundary_third_product_zero {N : ℕ} (h : ℝ×ℝ→ℝ) (x v : Walkers N)
    {i j : Fin N} (hij : i<j) (hx : x j=x i) (hv : v j-v i≤0)
    (hzero : ∀ u≤0,h (0,u)=0) : thirdProduct h x v=0 := by
  apply Finset.prod_eq_zero (i:=(i,j)) (by simp [ascPairs,hij])
  simp only [hx,sub_self]
  exact hzero _ hv

noncomputable def lampertiX {N : ℕ} (x v : Walkers N) (B : ℝ→Walkers N) (s : ℝ) : Walkers N :=
  fun i=>Real.exp (-(3/2:ℝ)*s)*(x i+v i*(Real.exp s-1)+∫ t in 0..(Real.exp s-1),B t i)

noncomputable def lampertiV {N : ℕ} (v : Walkers N) (B : ℝ→Walkers N) (s : ℝ) : Walkers N :=
  fun i=>Real.exp (-(1/2:ℝ)*s)*(v i+B (Real.exp s-1) i)

theorem actual_lamperti_position_derivative {N : ℕ} (x v : Walkers N) (B : ℝ→Walkers N)
    (hB : ∀ i,Continuous (fun s=>B s i)) (s : ℝ) (i : Fin N) :
    HasDerivAt (fun t=>lampertiX x v B t i)
      (lampertiV v B s i-(3/2:ℝ)*lampertiX x v B s i) s := by
  let T := Real.exp s-1
  have hT : HasDerivAt (fun t : ℝ=>Real.exp t-1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const 1
  have hb : HasDerivAt (fun u=>∫ t in 0..u,B t i) (B T i) T :=
    intervalIntegral.integral_hasDerivAt_right ((hB i).intervalIntegrable 0 T)
      (hB i).stronglyMeasurable.stronglyMeasurableAtFilter (hB i).continuousAt
  have hC := ((hT.const_mul (v i)).const_add (x i)).add (hb.comp s hT)
  have hd := ((hasDerivAt_id s).const_mul (-(3/2:ℝ))).exp
  have H := hd.mul hC
  convert H using 1
  unfold lampertiX lampertiV
  dsimp [T,Function.comp_def]
  have he : Real.exp (-(3/2:ℝ)*s)*Real.exp s=Real.exp (-(1/2:ℝ)*s) := by rw [←Real.exp_add]; congr 1; ring
  linear_combination -(v i+B (Real.exp s-1) i)*he

end XuSchwarz
