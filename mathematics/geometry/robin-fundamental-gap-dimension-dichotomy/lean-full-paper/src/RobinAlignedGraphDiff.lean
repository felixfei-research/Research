import RobinAlignedNormalSlope
import SteklovCellEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 800000
theorem ae_diff_on_unit_of_trim_lip {f : ℝ→ℝ}
    (h : ∀ e : ℝ,0<e→∃ C : ℝ≥0,LipschitzOnWith C f (Icc e (1-e))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),DifferentiableAt ℝ f x := by
  let e : ℕ→ℝ:=fun n=>1/(n+3)
  have he (n : ℕ) : 0<e n:=by dsimp [e]; positivity
  have H (n : ℕ) : ∀ᵐ x ∂(volume:Measure ℝ),x∈Icc (e n) (1-e n)→DifferentiableAt ℝ f x := by
    obtain ⟨C,hC⟩:=h _ (he n)
    exact (ae_restrict_iff' measurableSet_Icc).mp (ae_diffAt_Icc_of_lipschitzOn hC)
  have hAll : ∀ᵐ x ∂(volume:Measure ℝ),∀ n : ℕ,x∈Icc (e n) (1-e n)→DifferentiableAt ℝ f x :=
    ae_all_iff.mpr H
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hAll] with x hx hX
  obtain ⟨n,hn⟩:=exists_nat_gt (1/min x (1-x))
  have hMin : 0<min x (1-x):=lt_min hX.1 (sub_pos.mpr hX.2)
  have hE : e n<min x (1-x) := by
    dsimp [e]
    apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)+3)).mpr
    have H':=(div_lt_iff₀ hMin).mp hn
    nlinarith
  exact hx n ⟨hE.le.trans (min_le_left _ _),by linarith [hE.le.trans (min_le_right x (1-x))]⟩
theorem aligned_roof_ae_diff (K : DiameterAlignedBody) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),DifferentiableAt ℝ K.roof x := by
  apply ae_diff_on_unit_of_trim_lip
  intro e he
  obtain ⟨q,hq,hW,hWmax,hpos,hR,hF⟩:=K.width_trimmed_positive_and_lip e he
  exact ⟨_,hR⟩
theorem aligned_floor_ae_diff (K : DiameterAlignedBody) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),DifferentiableAt ℝ K.floor x := by
  apply ae_diff_on_unit_of_trim_lip
  intro e he
  obtain ⟨q,hq,hW,hWmax,hpos,hR,hF⟩:=K.width_trimmed_positive_and_lip e he
  refine ⟨(K.width q/e).toNNReal,?_⟩
  have H : LipschitzOnWith (K.width q/e).toNNReal (fun x=> -(-K.floor x)) (Icc e (1-e)):=hF.neg
  simpa only [neg_neg] using H
#print axioms ae_diff_on_unit_of_trim_lip
#print axioms aligned_roof_ae_diff
#print axioms aligned_floor_ae_diff
end RobinFull
