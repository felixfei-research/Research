import Singularity
import ZoomPartition

open MeasureTheory Set
open scoped BigOperators ComplexConjugate
noncomputable section
namespace SphericalFH

def weightFactor (N : ℕ) (γ : ℝ) (c z : ℂ) := base N z ^ (γ/2) / ‖z-c‖ ^ γ

theorem multiWeight_factored {ι : Type*} [Fintype ι] (N : ℕ) (γ : ι → ℝ) (c : ι → ℂ) (z : ℂ) :
    multiWeight N γ c z = microscopicBaseWeight N z * ∏ i, weightFactor N (γ i) (c i) z := by
  have hb : 0 < base N z := by unfold base radiusSq; positivity
  unfold multiWeight microscopicBaseWeight weightFactor
  rw [Finset.prod_div_distrib, finite_product_rpow_add _ hb, Real.rpow_add hb]
  rw [chargeSum,Finset.sum_div,mul_div_assoc]

theorem weightFactor_far (N : ℕ) (hN : 0 < N) {γ : ℝ} (hg : 0 ≤ γ)
    (c z : ℂ) (hz : 1 ≤ ‖z‖) (hcz : 2*‖c‖ ≤ ‖z‖) :
    weightFactor N γ c z ≤ (2:ℝ)^(3*γ/2) := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hB : base N z ≤ 2*‖z‖^2 := by
    unfold base radiusSq
    have hd : ‖z‖^2 / (N:ℝ) ≤ ‖z‖^2 := (div_le_self (sq_nonneg _) hN1)
    nlinarith [sq_nonneg (‖z‖-1)]
  have hdist : ‖z‖/2 ≤ ‖z-c‖ := by
    have H := norm_add_le (z-c) c
    rw [sub_add_cancel] at H
    linarith
  have hd0 : 0 < ‖z-c‖ := (half_pos hz0).trans_le hdist
  have h₁ := Real.rpow_le_rpow (show 0 ≤ base N z by unfold base radiusSq; positivity) hB (by positivity : 0 ≤ γ/2)
  have h₂ := Real.rpow_le_rpow (half_pos hz0).le hdist hg
  have h₃ : (2*‖z‖^2)^(γ/2) / (‖z‖/2)^γ = (2:ℝ)^(3*γ/2) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _),
      Real.div_rpow (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
    rw [show ‖z‖^2 = ‖z‖^(2:ℝ) by norm_num, ← Real.rpow_mul (norm_nonneg _),
      show (2:ℝ)*(γ/2)=γ by ring]
    have hn : ‖z‖^γ ≠ 0 := (Real.rpow_pos_of_pos hz0 _).ne'
    have hn' : (2:ℝ)^γ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [show (3:ℝ)*γ/2 = γ/2+γ by ring, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    field_simp [hn,hn']
  exact (div_le_div₀ (Real.rpow_nonneg (by positivity) _) h₁
    (Real.rpow_pos_of_pos (half_pos hz0) _) h₂).trans_eq h₃

theorem multiWeight_far {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ) (hγ : ∀ i, 0 ≤ γ i) (z : ℂ)
    (hz : 1 ≤ ‖z‖) (hh : ∀ i, 2*‖c i‖ ≤ ‖z‖) :
    multiWeight N γ c z ≤
      microscopicBaseWeight N z * (∏ i, (2:ℝ)^(3*γ i/2)) := by
  rw [multiWeight_factored]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by unfold base radiusSq; positivity) _)
  apply Finset.prod_le_prod
  · intro i hi
    unfold weightFactor
    exact div_nonneg (Real.rpow_nonneg (by unfold base radiusSq; positivity) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · exact fun i _ => weightFactor_far N hN (hγ i) _ _ hz (hh i)

#print axioms multiWeight_far
end SphericalFH
end

noncomputable section
namespace SphericalFH
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

def multiMono {ι : Type*} [Fintype ι] {N : ℕ}
    (γ : ι → ℝ) (c : ι → ℂ) (i j : Fin N) (z : ℂ) : ℂ :=
  z^(i:ℕ) * conj z^(j:ℕ) * Complex.ofReal (multiWeight N γ c z)

theorem multiMono_product {ι : Type*} [Fintype ι] {N : ℕ}
    (γ : ι → ℝ) (c : ι → ℂ) (i j : Fin N) (z : ℂ) :
    multiMono γ c i j z =
      z^(i:ℕ) * conj z^(j:ℕ) *
        Complex.ofReal (base N z ^ (-(N:ℝ)-1+chargeSum γ)) *
        ∏ k, Complex.ofReal (‖z-c k‖ ^ (-γ k)) := by
  unfold multiMono multiWeight
  simp only [Real.rpow_neg (norm_nonneg _),Finset.prod_inv_distrib,Complex.ofReal_inv,
    Complex.ofReal_prod, div_eq_mul_inv, Complex.ofReal_mul,mul_assoc]

theorem multiMono_continuous_away {ι : Type*} [Fintype ι] {N : ℕ}
    (γ : ι → ℝ) (c : ι → ℂ) (i j : Fin N) {s : Set ℂ}
    (hs : ∀ z ∈ s, ∀ k, z ≠ c k) :
    ContinuousOn (multiMono γ c i j) s := by
  rw [funext (multiMono_product γ c i j)]
  have hb : Continuous (base N) := by unfold base radiusSq; fun_prop
  have hbp : Continuous (fun z : ℂ => base N z ^ (-(N:ℝ)-1+chargeSum γ)) :=
    hb.rpow_const fun z => .inl (show base N z ≠ 0 by unfold base radiusSq; positivity)
  apply ContinuousOn.mul
  · exact (show Continuous (fun z : ℂ => z^(i:ℕ) * conj z^(j:ℕ) *
      Complex.ofReal (base N z ^ (-(N:ℝ)-1+chargeSum γ))) from by fun_prop).continuousOn
  · apply continuousOn_finset_prod
    intro k _
    have hd : Continuous (fun z : ℂ => ‖z-c k‖) := by fun_prop
    exact Complex.continuous_ofReal.comp_continuousOn
      (hd.continuousOn.rpow_const (fun z hz=> .inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs z hz k)))))

theorem multiMono_integrable_near_charge {ι : Type*} [Fintype ι]
    {N : ℕ} (γ : ι → ℝ) (c : ι → ℂ) (i j : Fin N)
    (hc : Function.Injective c) (hγ : ∀ k, γ k < 2) (k : ι) :
    ∃ R : ℝ, 0 < R ∧ IntegrableOn (multiMono γ c i j) (Metric.ball (c k) R) := by
  classical
  let s := c '' {l : ι | l ≠ k}
  have hfin : s.Finite := (Set.toFinite {l : ι | l ≠ k}).image c
  have hnc : c k ∈ sᶜ := by
    rintro ⟨l,hl,he⟩
    exact hl (hc he)
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl (c k) hnc
  let R := δ/2
  have hR : 0 < R := half_pos hδ
  let K := Metric.closedBall (c k) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKR : Metric.ball (c k) R ⊆ K := Metric.ball_subset_closedBall
  have hsep (z) (hz : z ∈ K) (l : ι) (hl : l ≠ k) : z ≠ c l := by
    intro he
    have hn : z ∈ sᶜ := hsub (by
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hδ))
    exact hn ⟨l,hl,he.symm⟩
  let preFactor := fun z : ℂ => z^(i:ℕ) * conj z^(j:ℕ) *
     Complex.ofReal (base N z ^ (-(N:ℝ)-1+chargeSum γ)) *
       ∏ l ∈ Finset.univ.erase k, Complex.ofReal (‖z-c l‖ ^ (-γ l))
  have hcont : ContinuousOn preFactor K := by
    have hb : Continuous (base N) := by unfold base radiusSq; fun_prop
    have hbp : Continuous (fun z : ℂ => base N z ^ (-(N:ℝ)-1+chargeSum γ)) :=
      hb.rpow_const fun z => .inl (show base N z ≠ 0 by unfold base radiusSq; positivity)
    apply ContinuousOn.mul
    · exact (show Continuous (fun z : ℂ => z^(i:ℕ) * conj z^(j:ℕ) *
        Complex.ofReal (base N z ^ (-(N:ℝ)-1+chargeSum γ))) from by fun_prop).continuousOn
    · apply continuousOn_finset_prod
      intro l hl
      have hd : Continuous (fun z : ℂ => ‖z-c l‖) := by fun_prop
      exact Complex.continuous_ofReal.comp_continuousOn
        (hd.continuousOn.rpow_const (fun z hz=> .inl (norm_ne_zero_iff.mpr
          (sub_ne_zero.mpr (hsep z hz l (Finset.ne_of_mem_erase hl))))))
  have hsing : IntegrableOn (fun z : ℂ => Complex.ofReal (‖z-c k‖ ^ (-γ k)))
      (Metric.ball (c k) R) := (integrable_norm_rpow_near (c k) R (γ k) hR (hγ k)).ofReal
  refine ⟨R,hR,(hsing.continuousOn_mul_of_subset hcont hK Metric.isOpen_ball.measurableSet hKR).congr ?_⟩
  filter_upwards with z
  rw [multiMono_product]
  unfold preFactor
  rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
#print axioms multiMono_integrable_near_charge
end SphericalFH
end

noncomputable section
namespace SphericalFH
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

set_option maxHeartbeats 1500000 in
theorem multiMono_integrable {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ) (i j : Fin N)
    (hc : Function.Injective c) (hγ : ∀ k, 0 ≤ γ k ∧ γ k < 2) :
    Integrable (multiMono γ c i j) := by
  classical
  choose R hR hlocal using multiMono_integrable_near_charge γ c i j hc (fun k => (hγ k).2)
  let U : Set ℂ := ⋃ k, Metric.ball (c k) (R k)
  have hU : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hIU : IntegrableOn (multiMono γ c i j) U := integrableOn_finite_iUnion.2 hlocal
  let B := 1+2* (∑ k, ‖c k‖)
  have hB : 1 ≤ B := by
    dsimp [B]
    have H : 0 ≤ ∑ k, ‖c k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hBc (k : ι) : 2*‖c k‖ ≤ B := by
    have H := Finset.single_le_sum (f := fun l => ‖c l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    dsimp [B]
    linarith
  let K := Metric.closedBall (0:ℂ) B \ U
  have hK : IsCompact K := (isCompact_closedBall _ _).diff hU
  have hCK : ContinuousOn (multiMono γ c i j) K :=
    multiMono_continuous_away γ c i j (fun z hz k hEq =>
      hz.2 (mem_iUnion.mpr ⟨k, hEq ▸ Metric.mem_ball_self (hR k)⟩))
  have hIK : IntegrableOn (multiMono γ c i j) K := hCK.integrableOn_compact hK
  let V := (Metric.ball (0:ℂ) B)ᶜ
  have hIV : IntegrableOn (multiMono γ c i j) V := by
    have Hi : Integrable (fun z : ℂ => (1+‖z‖^2)^(-(2:ℝ))) := by
      convert integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := (volume : Measure ℂ)) (r := 4)
        (by rw [Complex.finrank_real_complex]; norm_num) using 1 <;> norm_num
    let C := ∏ k, (2:ℝ)^(3* γ k/2)
    have hC : 0 ≤ C := Finset.prod_nonneg fun _ _=>Real.rpow_nonneg (by norm_num) _
    have HH : Integrable (fun z : ℂ => ((N:ℝ)^(N+1)*C) * (1+‖z‖^2)^(-(2:ℝ))) :=
      Hi.const_mul _
    apply HH.integrableOn.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold multiMono multiWeight base radiusSq
      fun_prop
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl (μ := (volume : Measure ℂ))] with z hz
      have hnorm : B ≤ ‖z‖ := by simpa [V,Metric.mem_ball,dist_zero_right] using hz
      have hm := multiWeight_far N hN γ c (fun k => (hγ k).1) z (hB.trans hnorm)
        (fun k => (hBc k).trans hnorm)
      have hn : 0 ≤ multiWeight N γ c z := by unfold multiWeight base radiusSq; positivity
      simp only [multiMono,norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hn,← pow_add]
      calc
        _ ≤ ‖z‖^((i:ℕ)+(j:ℕ)) * (microscopicBaseWeight N z*C) :=
          mul_le_mul_of_nonneg_left hm (pow_nonneg (norm_nonneg _) _)
        _ = (‖z‖^((i:ℕ)+(j:ℕ)) * microscopicBaseWeight N z)*C := by ring
        _ ≤ (((N:ℝ)^(N+1))*(1+‖z‖^2)^(-(2:ℝ)))*C :=
          mul_le_mul_of_nonneg_right (moment_times_base_bound hN i j z) hC
        _ = _ := by ring
  have hcover : U ∪ K ∪ V = univ := by
    ext z
    simp only [mem_union,mem_univ,iff_true]
    by_cases hu : z ∈ U
    · exact .inl (.inl hu)
    · by_cases hv : z ∈ V
      · exact .inr hv
      · exact .inl (.inr ⟨Metric.ball_subset_closedBall (by simpa [V] using hv),hu⟩)
  exact integrableOn_univ.mp (hcover ▸ (hIU.union hIK).union hIV)
#print axioms multiMono_integrable
end SphericalFH
end
