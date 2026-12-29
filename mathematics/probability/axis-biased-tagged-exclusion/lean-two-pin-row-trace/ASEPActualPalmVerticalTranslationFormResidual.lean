import ASEPActualPalmVerticalTranslationPrefix
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualVPathEnergyReal (f:Finset Site→ℂ) (B:Finset Site):ℝ:=∑p∈B,‖vDiff f B p‖^2

def actualVPathResidual (f g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  ∑p∈B,star (g B-g (vCloudCut p B))*vDiff f B p

theorem actualVPathEnergyNonneg (f:Finset Site→ℂ) (B:Finset Site):0≤actualVPathEnergyReal f B:=by unfold actualVPathEnergyReal;positivity

theorem actualVPathResidualNorm (f g:Finset Site→ℂ) (B:Finset Site):
    ‖actualVPathResidual f g B‖≤∑p∈B,‖g B-g (vCloudCut p B)‖*‖vDiff f B p‖:=by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum;intro p hp
  rw [norm_mul,norm_star]

theorem actualVPathPrefixTotal (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site) (hc:B.card=n):
    ∑p∈B,‖f B-f (vCloudCut p B)‖^2≤(n:ℝ)^2*actualVPathEnergyReal f B:=by
  calc
    _≤∑_p∈B,(n:ℝ)*actualVPathEnergyReal f B:=Finset.sum_le_sum (fun p hp=>by
      rw [norm_sub_rev];exact actualVCloudPrefixSquared n f B hc p)
    _=_:=by simp [hc];ring

theorem actualVPathEnergySum (n:ℕ) (f:Finset Site→ℂ) (T:Finset (Finset Site)) (hT:∀B∈T,B.card=n):
    ENNReal.ofReal (∑B∈T,actualVPathEnergyReal f B)≤complexExchangeEnergy n f:=by
  rw [ENNReal.ofReal_sum_of_nonneg (fun B _=>actualVPathEnergyNonneg f B)]
  apply le_trans _ (vActive_le_global n f)
  rw [←actualVEdgeEnergy,ENNReal.tsum_prod (f:=fun (B:Finset Site) (p:Site)=>vCutEnergy n f (B,p))]
  apply le_trans _ (ENNReal.sum_le_tsum T)
  apply Finset.sum_le_sum;intro B hB
  have hc:=hT B hB
  unfold actualVPathEnergyReal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  rw [tsum_eq_sum (s:=B) (fun p hp=>by simp [vCutEnergy,hc,hp])]
  apply Finset.sum_le_sum;intro p hp;simp [vCutEnergy,hc,hp]

theorem actualVFiniteResidualAbsBound (n:ℕ) (f g:Finset Site→ℂ) (T:Finset (Finset Site))
    (hT:∀ B∈T,B.card=n) :
    (∑ B∈T,‖actualVPathResidual f g B‖)^2≤(n:ℝ)^2*(∑ B∈T,actualVPathEnergyReal g B)*(∑ B∈T,actualVPathEnergyReal f B) := by
  let S:=T.sigma (fun B=>B)
  have hh : (∑ B∈T,‖actualVPathResidual f g B‖)≤∑ e∈S,‖g e.1-g (vCloudCut e.2 e.1)‖*‖vDiff f e.1 e.2‖ := by
    simp only [S,Finset.sum_sigma]
    exact Finset.sum_le_sum (fun B _=>actualVPathResidualNorm f g B)
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq S (fun e=>‖g e.1-g (vCloudCut e.2 e.1)‖) (fun e=>‖vDiff f e.1 e.2‖)
  have hg : ∑ e∈S,‖g e.1-g (vCloudCut e.2 e.1)‖^2≤(n:ℝ)^2*(∑ B∈T,actualVPathEnergyReal g B) := by
    simp only [S,Finset.sum_sigma,Finset.mul_sum]
    exact Finset.sum_le_sum fun B hB=>actualVPathPrefixTotal n g B (hT B hB)
  have hf:∑ e∈S,‖vDiff f e.1 e.2‖^2=∑ B∈T,actualVPathEnergyReal f B:=by simp [S,Finset.sum_sigma,actualVPathEnergyReal]
  apply ((sq_le_sq₀ (Finset.sum_nonneg fun _ _=>norm_nonneg _) (Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh).trans
  apply hc.trans
  rw [hf]
  exact mul_le_mul_of_nonneg_right hg (Finset.sum_nonneg fun _ _=>actualVPathEnergyNonneg _ _)

theorem actualVTriangularFiniteBound (n:ℕ) (f g:Finset Site→ℂ) (T:Finset (Finset Site))
    (hT:∀ B∈T,B.card=n) :ENNReal.ofReal ((∑ B∈T,‖actualVPathResidual f g B‖)^2)≤
      (n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f := by
  have h:=ENNReal.ofReal_le_ofReal (actualVFiniteResidualAbsBound n f g T hT)
  have hnon : 0≤(n:ℝ)^2*(∑ B∈T,actualVPathEnergyReal g B):=mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>actualVPathEnergyNonneg _ _)
  rw [ENNReal.ofReal_mul hnon,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  apply h.trans
  gcongr
  · exact actualVPathEnergySum n g T hT
  · exact actualVPathEnergySum n f T hT

theorem actualVFormResidualFinite (n:ℕ) (f g:Finset Site→ℂ) (T:Finset (Finset Site))
    (hT:∀ B∈T,B.card=n) :
    ENNReal.ofReal (‖(∑ B∈T,star (g B)*(f (tyCloud B)-f B))-
      (∑ B∈T,∑ p∈B,star (g (vCloudCut p B))*vDiff f B p)‖^2)≤
      (n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f := by
  have he : (∑ B∈T,star (g B)*(f (tyCloud B)-f B))-
      (∑ B∈T,∑ p∈B,star (g (vCloudCut p B))*vDiff f B p)=∑ B∈T,actualVPathResidual f g B := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro B hB
    rw [←actualVCloudTelescope f B,Finset.mul_sum,←Finset.sum_sub_distrib]
    unfold actualVPathResidual
    apply Finset.sum_congr rfl;intro p hp
    rw [star_sub,sub_mul]
  rw [he]
  apply le_trans _ (actualVTriangularFiniteBound n f g T hT)
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mpr (norm_sum_le _ _))

#print axioms actualVFormResidualFinite
end
end ASEPTwoPin
