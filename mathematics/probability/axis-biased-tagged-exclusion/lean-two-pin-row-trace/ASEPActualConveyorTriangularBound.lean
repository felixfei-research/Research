import ASEPActualConveyorPrefix
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def pathResidual (f g:Finset Site→ℂ) (B:Finset Site) : ℂ :=
  ∑ x∈conveyorIndices B, star (g B-g (cloudCut x B))*cutDiff f B x

theorem pathResidual_norm_le (f g:Finset Site→ℂ) (B:Finset Site) :
    ‖pathResidual f g B‖≤∑ x∈conveyorIndices B,‖g B-g (cloudCut x B)‖*‖cutDiff f B x‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum;intro x hx
  rw [norm_mul,norm_star]

theorem pathEnergySum_rows (n:ℕ) (f:Finset Site→ℂ) (T:Finset (Finset Site)) (hT:∀ B∈T,B.card=n) :
    ENNReal.ofReal (∑ B∈T,pathEnergyReal f B)≤conveyorRowsEnergy n f := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun B _=>pathEnergy_nonneg f B)]
  apply le_trans _ (conveyorActive_le_rows n f)
  rw [←exactCloudEdgeEnergy,ENNReal.tsum_prod (f:=fun (B:Finset Site) (x:ℤ)=>cutMoveEnergy n f (B,x))]
  apply le_trans _ (ENNReal.sum_le_tsum T)
  apply Finset.sum_le_sum;intro B hB
  have hc:=hT B hB
  unfold pathEnergyReal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  rw [tsum_eq_sum (s:=conveyorIndices B) (fun x hx=>by simp [cutMoveEnergy,hc,hx])]
  apply Finset.sum_le_sum;intro x hx;simp [cutMoveEnergy,hc,hx]

theorem finiteResidualAbsBound (n:ℕ) (f g:Finset Site→ℂ) (T:Finset (Finset Site))
    (hT:∀ B∈T,B.card=n) :
    (∑ B∈T,‖pathResidual f g B‖)^2≤(n:ℝ)^2*(∑ B∈T,pathEnergyReal g B)*(∑ B∈T,pathEnergyReal f B) := by
  let S:=T.sigma (fun B=>conveyorIndices B)
  have hh : (∑ B∈T,‖pathResidual f g B‖)≤∑ e∈S,‖g e.1-g (cloudCut e.2 e.1)‖*‖cutDiff f e.1 e.2‖ := by
    simp only [S,Finset.sum_sigma]
    exact Finset.sum_le_sum (fun B _=>pathResidual_norm_le f g B)
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq S (fun e=>‖g e.1-g (cloudCut e.2 e.1)‖) (fun e=>‖cutDiff f e.1 e.2‖)
  have hg : ∑ e∈S,‖g e.1-g (cloudCut e.2 e.1)‖^2≤(n:ℝ)^2*(∑ B∈T,pathEnergyReal g B) := by
    simp only [S,Finset.sum_sigma,Finset.mul_sum]
    exact Finset.sum_le_sum fun B hB=>triangular_prefix_bound n g B (hT B hB)
  have hf:∑ e∈S,‖cutDiff f e.1 e.2‖^2=∑ B∈T,pathEnergyReal f B:=by simp [S,Finset.sum_sigma,pathEnergyReal]
  apply ((sq_le_sq₀ (Finset.sum_nonneg fun _ _=>norm_nonneg _) (Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh).trans
  apply hc.trans
  rw [hf]
  exact mul_le_mul_of_nonneg_right hg (Finset.sum_nonneg fun _ _=>pathEnergy_nonneg _ _)

theorem actualConveyorTriangularFiniteBound (n:ℕ) (f g:Finset Site→ℂ) (T:Finset (Finset Site))
    (hT:∀ B∈T,B.card=n) :
    ENNReal.ofReal ((∑ B∈T,‖pathResidual f g B‖)^2)≤(n:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f := by
  have h:=ENNReal.ofReal_le_ofReal (finiteResidualAbsBound n f g T hT)
  have hnon : 0≤(n:ℝ)^2*(∑ B∈T,pathEnergyReal g B):=mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>pathEnergy_nonneg _ _)
  rw [ENNReal.ofReal_mul hnon,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  apply h.trans
  gcongr
  · exact pathEnergySum_rows n g T hT
  · exact pathEnergySum_rows n f T hT

theorem actualConveyorFormResidualFinite (n:ℕ) (f g:Finset Site→ℂ) (T:Finset (Finset Site))
    (hT:∀ B∈T,B.card=n) :
    ENNReal.ofReal (‖(∑ B∈T,star (g B)*(f (successorCloud B)-f B))-
      (∑ B∈T,∑ x∈conveyorIndices B,star (g (cloudCut x B))*cutDiff f B x)‖^2)≤
      (n:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f := by
  have he : (∑ B∈T,star (g B)*(f (successorCloud B)-f B))-
      (∑ B∈T,∑ x∈conveyorIndices B,star (g (cloudCut x B))*cutDiff f B x)=∑ B∈T,pathResidual f g B := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro B hB
    rw [←actualCloudTelescope f B,Finset.mul_sum,←Finset.sum_sub_distrib]
    unfold pathResidual
    apply Finset.sum_congr rfl;intro x hx
    rw [star_sub,sub_mul]
  rw [he]
  apply le_trans _ (actualConveyorTriangularFiniteBound n f g T hT)
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mpr (norm_sum_le _ _))

#print axioms pathEnergySum_rows
#print axioms actualConveyorTriangularFiniteBound
#print axioms actualConveyorFormResidualFinite
end
end ASEPTwoPin
