import MZVectorLineFourierL2Draft
open MeasureTheory Set
open scoped FourierTransform SchwartzMap ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace MZVectorLine
variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => LineL2 E

theorem fourierL2_eq_fourier_of_integrable (f : ℝ → E) (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (hF₂ : MemLp (𝓕 f) 2 volume) :
    (FourierL2 (hf₂.toLp f)) = hF₂.toLp (𝓕 f) := by
  let L := FourierL2 (I:=I)
  let u : L2 := L (hf₂.toLp f)
  let v : L2 := hF₂.toLp (𝓕 f)
  have hc (g : 𝓢(ℝ,E)) :
      inner ℂ u ((SchwartzMap.fourierTransformCLM ℂ g).toLp 2 volume)
        = inner ℂ v ((SchwartzMap.fourierTransformCLM ℂ g).toLp 2 volume) := by
    let k := SchwartzMap.fourierTransformCLM ℂ g
    change inner ℂ (L (hf₂.toLp f)) (k.toLp 2 volume) = inner ℂ v (k.toLp 2 volume)
    rw [← FourierL2_apply_test g, L.inner_map_map, L2.inner_def, L2.inner_def]
    have hL : (∫ x, inner ℂ ((hf₂.toLp f) x) ((g.toLp 2 volume) x)) =
        ∫ x, inner ℂ (f x) (g x) := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp, (g.memLp 2 (volume : Measure ℝ)).coeFn_toLp] with x hx hy
      rw [hx]
      congr 1
    have hR : (∫ x, inner ℂ (v x) ((L (g.toLp 2 volume)) x)) =
        ∫ x, inner ℂ (𝓕 f x) (k x) := by
      rw [show L (g.toLp 2 volume) = k.toLp 2 volume from FourierL2_apply_test g]
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp, (k.memLp 2 (volume : Measure ℝ)).coeFn_toLp] with x hx hy
      change inner ℂ (hF₂.toLp (𝓕 f) x) _ = _
      rw [hx]
      congr 1
    rw [hL, hR]
    have hinner (x y : ℂ) : inner ℂ x y = y * conj x := rfl
    simp only [PiLp.inner_apply, hinner]
    have hprod (p q : ℝ → E) (hp : MemLp p 2 volume) (hq : MemLp q 2 volume)
        (i : I) : Integrable (fun x => q x i * conj (p x i)) := by
      have hp' := hp.eval_piLp i
      have hq' := hq.eval_piLp i
      apply (L2.integrable_inner (𝕜:=ℂ) (hp'.toLp _) (hq'.toLp _)).congr
      filter_upwards [hp'.coeFn_toLp,hq'.coeFn_toLp] with x hx hy
      rw [hx,hy,hinner]
    rw [integral_finset_sum Finset.univ (fun i _ => hprod f g hf₂ (g.memLp 2 volume) i)]
    rw [integral_finset_sum Finset.univ (fun i _ => hprod (𝓕 f) k hF₂ (k.memLp 2 volume) i)]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := MZLine.parseval_of_integrable_transform (fun x => f x i) (fun x => g x i)
      (hf.eval_piLp i) (g.integrable.eval_piLp i)
      (by rw [show 𝓕 (fun x => g x i) = (fun x => k x i) from funext (fourier_coord g g.integrable i)]; exact (k.integrable (μ:=(volume : Measure ℝ))).eval_piLp i)
      ((EuclideanSpace.proj i).continuous.comp g.continuous)
    simpa only [fourier_coord f hf i, fourier_coord g g.integrable i, mul_comm] using hp
  have ha : ∀ y : L2, inner ℂ u y = inner ℂ v y := by
    intro y
    refine (coreIncl_dense (I:=I)).induction_on y
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro z
    rcases z.property with ⟨g,hg⟩
    obtain ⟨k,hk⟩ := (SchwartzMap.fourierTransformCLE ℂ).surjective g
    change g.toLp 2 volume = z.val at hg
    change inner ℂ u z.val = inner ℂ v z.val
    rw [← hg, ← hk]
    exact hc k
  change u=v
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (show inner ℂ (u-v) (u-v) = 0 by rw [inner_sub_left, ha]; simp)

#print axioms fourierL2_eq_fourier_of_integrable
end MZVectorLine
