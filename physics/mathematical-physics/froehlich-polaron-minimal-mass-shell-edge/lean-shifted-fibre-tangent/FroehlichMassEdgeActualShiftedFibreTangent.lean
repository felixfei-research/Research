/-
The literal shifted-fibre form argument at the minimal Fröhlich edge.
It uses the common essential floor even for shifted fibres which have
isolated levels below it. Finite-rank spectral penalties vanish weakly.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

open Set Filter
open scoped Topology InnerProductSpace BigOperators

noncomputable section
namespace FroehlichMassEdgeTangency

abbrev Momentum := EuclideanSpace ℝ (Fin 3)

section Projection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def finiteProjection {m : ℕ} (w : Fin m → H) (u : H) : H :=
  ∑ i, ⟪w i,u⟫_ℂ • w i

theorem finite_projection_mass_tends_zero {ι : Type*} (l : Filter ι) (u : ι → H)
    (hWeak : ∀ z : H, Tendsto (fun j => ⟪z,u j⟫_ℂ) l (𝓝 0))
    {m : ℕ} (w : Fin m → H) :
    Tendsto (fun j => ‖finiteProjection w (u j)‖^2) l (𝓝 0) := by
  have hEach (i : Fin m) : Tendsto (fun j => ⟪w i,u j⟫_ℂ • w i) l (𝓝 (0:H)) := by
    have hc : Tendsto (fun _ : ι => w i) l (𝓝 (w i)) := tendsto_const_nhds
    simpa only [zero_smul] using (hWeak (w i)).smul hc
  have hSum (s : Finset (Fin m)) :
      Tendsto (fun j => ∑ i ∈ s, ⟪w i,u j⟫_ℂ • w i) l (𝓝 (0:H)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0:H)) l (𝓝 0))
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi,add_zero] using (hEach i).add ih
  simpa only [finiteProjection,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (hSum Finset.univ).norm.pow 2

end Projection

private theorem inner_of_small_vector_and_bounded_vector {ι : Type*} (l : Filter ι)
    (d v : ι → Momentum) (hd : Tendsto d l (𝓝 0))
    (M : ℝ) (hv : ∀ᶠ j in l, ‖v j‖ ≤ M) :
    Tendsto (fun j => ⟪d j,v j⟫_ℝ) l (𝓝 0) := by
  have hc : Tendsto (fun _ : ι => M) l (𝓝 M) := tendsto_const_nhds
  have hUpper : Tendsto (fun j => ‖d j‖*M) l (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using hd.norm.mul hc
  have hLower : Tendsto (fun j => -(‖d j‖*M)) l (𝓝 0) := by
    simpa only [neg_zero] using hUpper.neg
  have hAbs : ∀ᶠ j in l, |⟪d j,v j⟫_ℝ| ≤ ‖d j‖*M :=
    hv.mono fun j hj => (abs_real_inner_le_norm (d j) (v j)).trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
    (hAbs.mono fun _ hj => (abs_le.mp hj).1) (hAbs.mono fun _ hj => (abs_le.mp hj).2)

section Shifted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Form expansion with the physical half kinetic coefficient. The
variable s is a fixed displacement in the same true momentum space. -/
def shiftedFormValue (E : ℝ) (Pstar P v s : Momentum) : ℝ :=
  E + ⟪Pstar+s-P,v⟫_ℝ+(1/2 : ℝ)*‖Pstar+s-P‖^2

theorem actual_shifted_fibre_one_sided_test {ι : Type*} (l : Filter ι) (u : ι → H)
    (P v : ι → Momentum) (Pstar : Momentum) (E : ι → ℝ) (Estar M : ℝ)
    (hP : Tendsto P l (𝓝 Pstar)) (hE : Tendsto E l (𝓝 Estar))
    (hv : ∀ᶠ j in l, ‖v j‖ ≤ M)
    (hWeak : ∀ z : H, Tendsto (fun j => ⟪z,u j⟫_ℂ) l (𝓝 0))
    (hSpectral : ∀ s : Momentum, ∀ η > 0, ∃ m : ℕ, ∃ w : Fin m → H, ∃ C : ℝ,
      ∀ᶠ j in l,
        Estar-η-C*‖finiteProjection w (u j)‖^2 ≤ shiftedFormValue (E j) Pstar (P j) (v j) s)
    (s : Momentum) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ j in l, -(1/2 : ℝ)*‖s‖^2-η ≤ ⟪s,v j⟫_ℝ := by
  obtain ⟨m,w,C,hSpec⟩ := hSpectral s (η/2) (by linarith)
  have hpConst : Tendsto (fun _ : ι => Pstar) l (𝓝 Pstar) := tendsto_const_nhds
  have hd : Tendsto (fun j => Pstar-P j) l (𝓝 0) := by
    simpa only [sub_self] using hpConst.sub hP
  have hDot := inner_of_small_vector_and_bounded_vector l (fun j => Pstar-P j) v hd M hv
  have hpsConst : Tendsto (fun _ : ι => Pstar+s) l (𝓝 (Pstar+s)) := tendsto_const_nhds
  have hDis : Tendsto (fun j => Pstar+s-P j) l (𝓝 s) := by
    have he : Pstar+s-Pstar = s := by abel
    simpa only [he] using hpsConst.sub hP
  have hHalf : Tendsto (fun _ : ι => (1/2:ℝ)) l (𝓝 (1/2:ℝ)) := tendsto_const_nhds
  have hC : Tendsto (fun _ : ι => C) l (𝓝 C) := tendsto_const_nhds
  have hW := hC.mul (finite_projection_mass_tends_zero l u hWeak w)
  have hSum : Tendsto (fun j => E j+⟪Pstar-P j,v j⟫_ℝ+
      (1/2:ℝ)*‖Pstar+s-P j‖^2+C*‖finiteProjection w (u j)‖^2) l
      (𝓝 (Estar+(1/2:ℝ)*‖s‖^2)) := by
    simpa only [add_zero,mul_zero] using
      ((hE.add hDot).add (hHalf.mul (hDis.norm.pow 2))).add hW
  have hTail := (tendsto_order.1 hSum).2 (Estar+(1/2:ℝ)*‖s‖^2+η/2) (by linarith)
  filter_upwards [hSpec,hTail] with j hj hj'
  have he : Pstar+s-P j = s+(Pstar-P j) := by abel
  unfold shiftedFormValue at hj
  rw [he,inner_add_left] at hj
  rw [he] at hj'
  linarith only [hj,hj']

/-- The six fixed signed coordinate shifts suffice; no limiting test
depending on j and no choice of a velocity limit point are required. -/
theorem actual_shifted_fibre_velocities_tend_zero {ι : Type*} (l : Filter ι) (u : ι → H)
    (P v : ι → Momentum) (Pstar : Momentum) (E : ι → ℝ) (Estar M : ℝ)
    (hP : Tendsto P l (𝓝 Pstar)) (hE : Tendsto E l (𝓝 Estar))
    (hv : ∀ᶠ j in l, ‖v j‖ ≤ M)
    (hWeak : ∀ z : H, Tendsto (fun j => ⟪z,u j⟫_ℂ) l (𝓝 0))
    (hSpectral : ∀ s : Momentum, ∀ η > 0, ∃ m : ℕ, ∃ w : Fin m → H, ∃ C : ℝ,
      ∀ᶠ j in l,
        Estar-η-C*‖finiteProjection w (u j)‖^2 ≤ shiftedFormValue (E j) Pstar (P j) (v j) s) :
    Tendsto v l (𝓝 0) := by
  have hTest := actual_shifted_fibre_one_sided_test l u P v Pstar E Estar M hP hE hv hWeak hSpectral
  have hCoord (d : ℝ) (hd : 0 < d) (i : Fin 3) : ∀ᶠ j in l, |(v j) i| ≤ d := by
    have hη : 0 < d^2/2 := div_pos (pow_pos hd 2) (by norm_num)
    have hp := hTest (EuclideanSpace.single i d) (d^2/2) hη
    have hm := hTest (EuclideanSpace.single i (-d)) (d^2/2) hη
    filter_upwards [hp,hm] with j hj hk
    have hplus : -(1/2 : ℝ)*d^2-d^2/2 ≤ d*(v j) i := by
      simpa [EuclideanSpace.inner_single_left,RCLike.conj_to_real,EuclideanSpace.norm_single,
        Real.norm_eq_abs,abs_of_pos hd] using hj
    have hminus : -(1/2 : ℝ)*d^2-d^2/2 ≤ (-d)*(v j) i := by
      simpa [EuclideanSpace.inner_single_left,RCLike.conj_to_real,EuclideanSpace.norm_single,
        Real.norm_eq_abs,abs_of_pos hd] using hk
    refine abs_le.2 ⟨(mul_le_mul_iff_of_pos_left hd).1 ?_,(mul_le_mul_iff_of_pos_left hd).1 ?_⟩
    · nlinarith only [hplus]
    · nlinarith only [hminus]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have he : ∀ᶠ j in l, ∀ i : Fin 3, |(v j) i| ≤ ε/4 :=
    eventually_all.2 fun i => hCoord (ε/4) (by linarith) i
  refine he.mono fun j hj => ?_
  rw [dist_zero_right]
  have hN : ‖v j‖^2 ≤ 3*(ε/4)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 3, (ε/4)^2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hj i) 2
      _ = _ := by simp [nsmul_eq_mul]
  by_contra! hn
  have ha := pow_le_pow_left₀ hε.le hn 2
  nlinarith only [hN,ha,pow_pos hε 2]

end Shifted
end FroehlichMassEdgeTangency

#print axioms FroehlichMassEdgeTangency.finite_projection_mass_tends_zero
#print axioms FroehlichMassEdgeTangency.actual_shifted_fibre_velocities_tend_zero
