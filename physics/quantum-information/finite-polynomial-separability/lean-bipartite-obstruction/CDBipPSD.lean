import CDBipPhysicalLinear
import CDBipSevenSpan

open Complex Set Filter Matrix
open scoped BigOperators ComplexOrder Topology
noncomputable section
namespace CDBipartite

def quad5 (M : Matrix (Fin 5) (Fin 5) ℂ) (v : Fin 5→ℂ) :=
  ∑ i, ∑ j, star (v i)*M i j*v j

theorem quad5_is_form (M : Matrix (Fin 5) (Fin 5) ℂ) (v : Fin 5→ℂ) :
    quad5 M v = star v ⬝ᵥ (M *ᵥ v) := by
  simp [quad5,dotProduct,mulVec,Finset.mul_sum,mul_assoc]

theorem quad5_outer (w v : Fin 5→ℂ) :
    quad5 (outer w) v = (normSq (∑ i,star (v i)*w i):ℂ) := by
  let f := fun i => star (v i)*w i
  have h (i j : Fin 5) : star (v i)*outer w i j*v j=f i*star (f j) := by
    simp only [outer,f,StarMul.star_mul,star_star]
    ring
  simp_rw [quad5,h,←Finset.mul_sum,←Finset.sum_mul]
  have hs : (∑ j, star (f j)) = star (∑ j,f j) := (map_sum (starRingEnd ℂ) f Finset.univ).symm
  rw [hs]
  exact Complex.mul_conj _

def quad5_linear (v : Fin 5→ℂ) : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℝ] ℂ where
  toFun := fun M => quad5 M v
  map_add' := by
    intro M N
    simp [quad5,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a M
    simp only [quad5,Matrix.smul_apply,RingHom.id_apply,Complex.real_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem quad5_L_pos (v : Fin 5→ℂ) (hv : v≠0) : 0 < (quad5 (massMatrix momentL) v).re := by
  let R := fun p : ℝ×ℝ×ℝ => fun k : Fin 5 =>
    binomialPower (spinA p.2.2) (spinB p.1 p.2.1 p.2.2) k.val
  have hS (i : Fin 7) : Seven i∈omega := by fin_cases i <;> norm_num [Seven,omega,SphereQuartic]
  have hi : ∃ i : Fin 5, (∑ k : Fin 5, star (v k)*R (five i) k)≠0 := by
    by_contra! hz
    have h := five_spinor_fourth_independent (fun k=>star (v k)) hz
    apply hv
    funext k
    have hk := congrFun h k
    exact star_eq_zero.mp hk
  obtain ⟨i,hi⟩ := hi
  have hpos : 0 < ∑ j : Fin 7, (1/7:ℝ) * normSq (∑ k : Fin 5, star (v k)*R (Seven j) k) := by
    apply Finset.sum_pos'
    · intro j _; exact mul_nonneg (by norm_num) (normSq_nonneg _)
    · exact ⟨⟨i.val,by have := i.isLt; omega⟩,Finset.mem_univ _,mul_pos (by norm_num) (normSq_pos.mpr hi)⟩
  change 0 < ((quad5_linear v) (massLin momentL)).re
  unfold momentL
  simp only [map_sum,map_smul,Complex.real_smul,Complex.re_sum]
  change 0 < (∑ i : Fin 7, ((1/7:ℝ):ℂ) * quad5 (massMatrix (featXYZ (Seven i))) v).re
  simp_rw [mass_eval _ (hS _),quad5_outer]
  push_cast
  simpa [R] using hpos

private theorem entry_diff (v : Fin 5→ℂ) (hv : ‖v‖=1) (A B : Matrix (Fin 5) (Fin 5) ℂ)
    (ε : ℝ) (he : 0<ε) (hAB : ∀ i j, ‖A i j-B i j‖≤ε) :
    ‖quad5 A v-quad5 B v‖ ≤ 25*ε := by
  have eq1 : quad5 A v-quad5 B v=∑ i,∑ j, star (v i)*(A i j-B i j)*v j := by
    unfold quad5
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  have hV (i : Fin 5) : ‖v i‖ ≤ 1 := by rw [←hv]; exact norm_le_pi_norm v i
  rw [eq1]
  calc
    _ ≤ ∑ i, ‖∑ j, star (v i)*(A i j-B i j)*v j‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, ε := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      simp only [norm_mul,norm_star]
      calc
        _ ≤ (1*ε)*1 :=
          mul_le_mul (mul_le_mul (hV i) (hAB i j) (norm_nonneg _) zero_le_one)
            (hV j) (by positivity) (by positivity)
        _ = _ := by ring
    _ = _ := by norm_num; ring

theorem local_mass_PSD : ∀ᶠ m in 𝓝 momentL, (massMatrix m).PosSemidef := by
  let K := Metric.sphere (0 : Fin 5→ℂ) 1
  have hK : IsCompact K := isCompact_sphere _ _
  have hne : K.Nonempty := ⟨fun _=>1,by simp [K,Metric.mem_sphere,dist_zero_right]⟩
  have hc : Continuous (fun v=>(quad5 (massMatrix momentL) v).re) := by
    unfold quad5
    fun_prop
  obtain ⟨v0,hv0,hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hv0n : ‖v0‖=1 := by simpa [K,Metric.mem_sphere,dist_zero_right] using hv0
  let b := (quad5 (massMatrix momentL) v0).re
  have hb : 0<b := quad5_L_pos _ (by intro he; rw [he,norm_zero] at hv0n; norm_num at hv0n)
  have hE (i j : Fin 5) : ∀ᶠ m in 𝓝 momentL, ‖massMatrix m i j-massMatrix momentL i j‖≤b/50 := by
    have H : Continuous (fun m=>‖massMatrix m i j-massMatrix momentL i j‖) := by
      unfold massMatrix pairC
      fun_prop
    exact (H.continuousAt (x:=momentL)).eventually (by simpa using ge_mem_nhds (div_pos hb (by norm_num : (0:ℝ)<50)))
  have HH : ∀ᶠ m in 𝓝 momentL, ∀ ij : Fin 5×Fin 5,
      ‖massMatrix m ij.1 ij.2-massMatrix momentL ij.1 ij.2‖ ≤ b/50 :=
    Filter.eventually_all.mpr fun ij=>hE ij.1 ij.2
  filter_upwards [HH] with m h
  refine ⟨mass_hermitian m,?_⟩
  intro v
  by_cases hv : v=0
  · simp [hv]
  let k : ℝ := ‖v‖⁻¹
  have hk : 0<k := inv_pos.mpr (norm_pos_iff.mpr hv)
  let w : Fin 5→ℂ := k • v
  have hw : ‖w‖=1 := by rw [show w=k • v by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hk]; exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hwK : w∈K := by simpa [K,Metric.mem_sphere,dist_zero_right] using hw
  have hGap := entry_diff w hw (massMatrix m) (massMatrix momentL) (b/50) (by positivity) (fun i j=>h (i,j))
  have hR := Complex.abs_re_le_norm (quad5 (massMatrix m) w-quad5 (massMatrix momentL) w)
  rw [Complex.sub_re] at hR
  have hMin : b≤(quad5 (massMatrix momentL) w).re := hmin hwK
  have hW : 0≤(quad5 (massMatrix m) w).re := by linarith [neg_abs_le ((quad5 (massMatrix m) w).re-(quad5 (massMatrix momentL) w).re)]
  have hscale : quad5 (massMatrix m) w = ((k^2:ℝ):ℂ)*quad5 (massMatrix m) v := by
    simp only [quad5,w,Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [StarMul.star_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  rw [hscale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hW
  have hvR : 0≤(quad5 (massMatrix m) v).re := nonneg_of_mul_nonneg_right hW (sq_pos_of_ne_zero hk.ne')
  rw [←quad5_is_form,Complex.nonneg_iff]
  exact ⟨hvR,(by rw [quad5_is_form]; exact (mass_hermitian m).im_star_dotProduct_mulVec_self v |>.symm)⟩

#print axioms local_mass_PSD
end CDBipartite
