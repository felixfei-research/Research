import MZBlockBiasMainDraft

open Set MeasureTheory Finset intervalIntegral
noncomputable section
namespace MZBlockBias

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def actualBlockResolvent (C : ℝ → E) (z : ℂ) (N : ℕ) (h : ℝ) : E :=
  ((((h:ℂ)/(1+h*z))) •
    ∑ k ∈ range N, (((1-(k:ℝ)/N:ℝ):ℂ)*(1+h*z)⁻¹^k) • C ((k:ℝ)*h))

theorem actualBlockResolvent_eq (C : ℝ → E) (z : ℂ) (N : ℕ) (h : ℝ) (hh : 0<h)
    (hN : N≠0) : actualBlockResolvent C z N h = rationalModel C z N h := by
  unfold actualBlockResolvent rationalModel
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k<N := mem_range.mp hk
  have hpos : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have ht : taper ((N:ℝ)*h) ((k:ℝ)*h)=1-(k:ℝ)/N := by
    have hid : (k:ℝ)*h/((N:ℝ)*h)=(k:ℝ)/N := by field_simp
    unfold taper
    rw [hid,max_eq_left]
    exact sub_nonneg.mpr ((div_le_one hpos).mpr (Nat.cast_le.mpr hk'.le))
  rw [rationalTaper,ht,actualWeight,← Complex.coe_smul,smul_smul,smul_smul]
  congr 1
  rw [pow_succ,div_eq_mul_inv]
  ring

/-- Exact block-law frequency bias, on a uniform strip and bounded frequency set (P.14).
No derivatives of the original correlation are used. -/
theorem exact_block_frequency_bias
    (C : ℝ → E) (hC : Continuous C)
    (M γ B Λ : ℝ) (hM : 0≤M) (hγ : 0<γ) (hΛ : 0≤Λ)
    (decay : ∀ t≥0, ‖C t‖≤M*Real.exp (-γ*t))
    (lip : ∀ x≥0, ∀ y≥0, ‖C x-C y‖ ≤ Λ*|x-y|)
    (z : ℂ) (hz : ‖z‖≤B) (hzre : -γ/4≤z.re)
    (N : ℕ) (h : ℝ) (hh : 0<h) (hh' : h≤1)
    (hsmall : h*B≤1) (hsmall' : γ*h/3≤1/4)
    (hT : 1≤(N:ℝ)*h) :
    ‖actualBlockResolvent C z N h -
      ∫ t in Ioi (0:ℝ), laplaceInput C (z+((1/((N:ℝ)*h):ℝ):ℂ)) t‖ ≤
      (M/((γ/4)^2)/(γ/2))/((N:ℝ)*h)^2 +
        (cellConstant M γ B Λ/(γ/6))*Real.sqrt h := by
  let T := (N:ℝ)*h
  have hTp : 0<T := by dsimp [T]; linarith
  have hT' : 1≤T := hT
  have hN : N≠0 := by
    intro h0
    subst N
    simp [T] at hTp
  let D : ℝ → ℝ := fun t => cellConstant M γ B Λ*Real.sqrt h*Real.exp (-(γ/6)*t)
  let Q : ℕ → E := fun k => rationalTaper z T h k • C ((k:ℝ)*h)
  have hD : Continuous D := by unfold D; fun_prop
  have hF : Continuous (taperedInput C z T) := by
    unfold taperedInput taper laplaceInput
    fun_prop
  have hDnn : 0≤cellConstant M γ B Λ*Real.sqrt h := by
    have hB : 0≤B := (norm_nonneg z).trans hz
    unfold cellConstant
    positivity
  have hiD : IntegrableOn D (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(γ/6)<0) 0).const_mul _
  have hactual : (∫ t in Ioi (0:ℝ), taperedInput C z T t) =
      ∫ t in (0:ℝ)..T, taperedInput C z T t := by
    rw [intervalIntegral.integral_of_le hTp.le, ← Set.Ioc_union_Ioi_eq_Ioi hTp.le]
    apply integral_union_eq_left_of_forall measurableSet_Ioi
    intro t ht
    have hzero : taper T t=0 :=
      max_eq_right (by have : 1≤t/T := (le_div_iff₀ hTp).mpr (by simpa using ht.le); linarith)
    simp [taperedInput,hzero]
  have hdD : (∫ t in (0:ℝ)..T, D t) ≤ (cellConstant M γ B Λ/(γ/6))*Real.sqrt h := by
    rw [intervalIntegral.integral_of_le hTp.le]
    calc
      _ ≤ ∫ t in Ioi (0:ℝ), D t := by
        apply setIntegral_mono_set hiD
        · exact Filter.Eventually.of_forall (fun t => mul_nonneg hDnn (Real.exp_nonneg _))
        · exact Set.Ioc_subset_Ioi_self.eventuallyLE
      _ = _ := by
        unfold D
        rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (by linarith : -(γ/6)<0)]
        simp
        ring
  have hc' := guarded_left_cell_sum (taperedInput C z T) Q D h hh.le N hF hD
    (fun k _ t ht => actual_cell_error C M γ B Λ T h t z k hM hγ hΛ hT' hh hh' hsmall hsmall'
      hz hzre decay lip ht)
  change ‖rationalModel C z N h - (∫ t in (0:ℝ)..T, taperedInput C z T t)‖ ≤ _ at hc'
  rw [actualBlockResolvent_eq C z N h hh hN]
  let L := ∫ t in Ioi (0:ℝ),laplaceInput C (z+((1/T:ℝ):ℂ)) t
  let A := ∫ t in Ioi (0:ℝ),taperedInput C z T t
  change ‖rationalModel C z N h - L‖ ≤ _
  calc
    _ ≤ ‖rationalModel C z N h - A‖+‖A-L‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (cellConstant M γ B Λ/(γ/6))*Real.sqrt h +(M/((γ/4)^2*T^2))/(γ/2) := by
      exact add_le_add (by unfold A; rw [hactual]; exact hc'.trans hdD)
        (taper_actual_shift C hC M γ T hM hγ hTp decay z hzre)
    _ = _ := by change _=(M/((γ/4)^2)/(γ/2))/T^2+(cellConstant M γ B Λ/(γ/6))*Real.sqrt h; ring

/-- Uniform on each compact subset of the printed strip, for the original half-line
exponential and Lipschitz assumptions. The constants are independent of block length. -/
theorem compact_exact_block_frequency_bias
    (C : ℝ → E) (M γ Λ : ℝ) (hM : 0≤M) (hγ : 0<γ) (hΛ : 0≤Λ)
    (decay : ∀ t≥0, ‖C t‖≤M*Real.exp (-γ*t))
    (lip : ∀ x≥0, ∀ y≥0, ‖C x-C y‖ ≤ Λ*|x-y|)
    (S : Set ℂ) (hS : IsCompact S) (hSre : ∀ z∈S, -γ/4<z.re) :
    ∃ A>0, ∃ δ>0, ∀ z∈S, ∀ (N : ℕ) (h : ℝ),
      0<h → h≤δ → 1≤(N:ℝ)*h →
      ‖actualBlockResolvent C z N h -
        ∫ t in Ioi (0:ℝ), laplaceInput C (z+((1/((N:ℝ)*h):ℝ):ℂ)) t‖ ≤
      A * (1/((N:ℝ)*h)^2+Real.sqrt h) := by
  obtain ⟨B,hB,hBound⟩ := hS.isBounded.exists_pos_norm_le
  let δ : ℝ := min 1 (min (1/B) (3/(4*γ)))
  have hδ : 0<δ := by unfold δ; positivity
  let U := M/((γ/4)^2)/(γ/2)
  let V := cellConstant M γ B Λ/(γ/6)
  let A := max 1 (max U V)
  have hA : 0<A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨A,hA,δ,hδ,?_⟩
  intro z hz N h hh hhδ hT
  let F : ℝ → E := fun t => C (max t 0)
  have hF_eq (t : ℝ) (ht : 0≤t) : F t=C t := by simp [F, max_eq_left ht]
  have hC : ContinuousOn C (Ici 0) := by
    let L : NNReal := ⟨Λ,hΛ⟩
    have hL : LipschitzOnWith L C (Ici 0) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [dist_eq_norm, Real.dist_eq]
        exact lip x hx y hy
    exact hL.continuousOn
  have hF : Continuous F := by
    exact hC.comp_continuous (by fun_prop : Continuous (fun t : ℝ => max t 0))
      (fun t => le_max_right t 0)
  have hf1 : actualBlockResolvent F z N h = actualBlockResolvent C z N h := by
    unfold actualBlockResolvent
    congr 1
    apply sum_congr rfl
    intro k _
    rw [hF_eq _ (by positivity)]
  have hf2 : (∫ t in Ioi (0:ℝ),laplaceInput F (z+((1/((N:ℝ)*h):ℝ):ℂ)) t) =
      ∫ t in Ioi (0:ℝ),laplaceInput C (z+((1/((N:ℝ)*h):ℝ):ℂ)) t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold laplaceInput
    rw [hF_eq _ ht.le]
  have hh1 : h≤1 := hhδ.trans (min_le_left _ _)
  have hlocal : h≤min (1/B) (3/(4*γ)) := hhδ.trans (min_le_right _ _)
  have hh2 : h*B≤1 := (le_div_iff₀ hB).mp (hlocal.trans (min_le_left _ _))
  have hh3 : γ*h/3≤1/4 := by
    have h₀ := (le_div_iff₀ (by positivity : 0<4*γ)).mp (hlocal.trans (min_le_right _ _))
    nlinarith
  have he := exact_block_frequency_bias F hF M γ B Λ hM hγ hΛ
    (fun t ht => by rw [hF_eq _ ht]; exact decay t ht)
    (fun x hx y hy => by rw [hF_eq _ hx,hF_eq _ hy]; exact lip x hx y hy)
    z (hBound z hz) (hSre z hz).le N h hh hh1 hh2 hh3 hT
  rw [hf1,hf2] at he
  refine he.trans ?_
  have hUA : U≤A := (le_max_left _ _).trans (le_max_right _ _)
  have hVA : V≤A := (le_max_right _ _).trans (le_max_right _ _)
  change U/((N:ℝ)*h)^2 + V*Real.sqrt h ≤ _
  rw [div_eq_mul_inv, ← one_div, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hUA (by positivity))
    (mul_le_mul_of_nonneg_right hVA (Real.sqrt_nonneg _))

#print axioms actualBlockResolvent_eq
#print axioms exact_block_frequency_bias
end MZBlockBias

#print axioms MZBlockBias.compact_exact_block_frequency_bias
