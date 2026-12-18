import JungGeometry
namespace TruncatedCircumradius
open Set
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
theorem weighted_centered_variance {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → V)
    (hw : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i*w j*‖v i-v j‖^2) =
      2*((∑ i, w i*‖v i‖^2)-‖∑ i, w i • v i‖^2) := by
  have hnorm (i j : ι) : w i*w j*‖v i-v j‖^2 =
      w j*(w i*‖v i‖^2) + w i*(w j*‖v j‖^2) -
        (2*w i)*(w j*(@inner ℝ V _ (v i) (v j))) := by
    rw [norm_sub_sq_real]
    ring
  have hinner (i : ι) : ∑ j, w j * @inner ℝ V _ (v i) (v j) =
      @inner ℝ V _ (v i) (∑ j, w j • v j) := by
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right]
  have hrow (i : ι) : (∑ j, w i*w j*‖v i-v j‖^2) =
      w i*‖v i‖^2+w i*(∑ j, w j*‖v j‖^2)-
        2*(@inner ℝ V _ (w i • v i) (∑ j, w j • v j)) := by
    simp_rw [hnorm,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,hw,hinner,one_mul,real_inner_smul_left]
    ring
  simp_rw [hrow,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    hw,one_mul,← sum_inner,real_inner_self_eq_norm_sq]
  ring

theorem radius_lower_of_fullEquidistant {K : Set V} (hK : IsCompact K) (hn : K.Nonempty)
    {D : ℝ} (hf : fullEquidistant K D) :
    D^2*(1-((Module.finrank ℝ V+1:ℕ):ℝ)⁻¹) ≤ 2*circumradius K^2 := by
  classical
  obtain ⟨z,hz,he⟩ := hf
  obtain ⟨c,hc,_⟩ := exists_enclosing_center hK hn
  obtain ⟨y,hy,hyr,hyR⟩ := radiusFrom_attained hK hn c
  let n := Module.finrank ℝ V + 1
  let w : Fin n → ℝ := fun _ => (n:ℝ)⁻¹
  let v : Fin n → V := fun i => z i-c
  have hn0 : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hw : ∑ i, w i = 1 := by simp [w,mul_inv_cancel₀ hn0.ne']
  have hV (i : Fin n) : ‖v i‖ ≤ circumradius K := hc ▸ hyR _ (hz i)
  have hsum : ∑ i, w i*‖v i‖^2 ≤ circumradius K^2 := by
    calc
      _ ≤ ∑ i, w i*circumradius K^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn0.le)
        nlinarith [hV i,norm_nonneg (v i)]
      _ = _ := by rw [← Finset.sum_mul,hw,one_mul]
  have hdist (i j : Fin n) : ‖v i-v j‖ = if i=j then 0 else D := by
    split_ifs with h
    · subst j; simp
    · rw [show v i-v j=z i-z j by dsimp [v]; abel,← dist_eq_norm]
      exact he i j h
  have hrow (i : Fin n) : (∑ j, w i*w j*‖v i-v j‖^2) = w i*(1-w i)*D^2 := by
    have H (j : Fin n) : w i*w j*‖v i-v j‖^2 =
        w i*w j*D^2 - (if i=j then w i^2*D^2 else 0) := by
      rw [hdist]
      split_ifs with h
      · subst j; ring
      · ring
    simp_rw [H,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hw,mul_one]
    simp
    <;> ring
  have hweights : (∑ i, w i*(1-w i)*D^2) = D^2*(1-(n:ℝ)⁻¹) := by
    change (∑ _ : Fin n, (n:ℝ)⁻¹*(1-(n:ℝ)⁻¹)*D^2) = _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hn0.ne']
    <;> ring
  have hvar := weighted_centered_variance w v hw
  simp_rw [hrow] at hvar
  rw [hweights] at hvar
  change D^2*(1-(n:ℝ)⁻¹) ≤ _
  nlinarith [sq_nonneg ‖∑ i, w i • v i‖]
end
end TruncatedCircumradius
