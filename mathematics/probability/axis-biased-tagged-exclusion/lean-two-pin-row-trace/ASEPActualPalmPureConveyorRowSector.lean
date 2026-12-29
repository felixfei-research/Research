import ASEPActualPalmOrdinaryRaiseDegreeZero
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace (Finset Site) := ⊤
set_option maxHeartbeats 2000000
def actualPureConveyorTerm (f g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  star (g B)*(f (successorCloud B)-f (B))

def actualPureConveyorMajorant (f g:Finset Site→ℂ) (B:Finset Site):ℝ:=
  ‖g B‖^2+‖f (successorCloud B)‖^2+‖f (B)‖^2

theorem actualPureConveyorTerm_bound (f g:Finset Site→ℂ) (B:Finset Site):
    ‖actualPureConveyorTerm f g B‖≤actualPureConveyorMajorant f g B:=by
  unfold actualPureConveyorTerm actualPureConveyorMajorant
  rw [norm_mul,norm_star]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans
  nlinarith [sq_nonneg (‖g B‖-‖f (successorCloud B)‖),sq_nonneg (‖g B‖-‖f (B)‖)]

theorem actualPureConveyorMajorant_summable (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Summable (actualPureConveyorMajorant f g) :=
  (hg.add (hf.comp_injective successorCloud_injective)).add hf

theorem actualPureConveyorMajorant_integrable (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Integrable (actualPureConveyorMajorant f g) Measure.count:=by
  apply integrable_count_iff.mpr
  have h:∀ B,‖actualPureConveyorMajorant f g B‖=actualPureConveyorMajorant f g B:=by intro B; rw [Real.norm_eq_abs,abs_of_nonneg (by unfold actualPureConveyorMajorant;positivity)]
  simp_rw [h];exact actualPureConveyorMajorant_summable f g hf hg

theorem actualPureConveyorTerm_integrable (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Integrable (actualPureConveyorTerm f g) Measure.count:=by
  apply integrable_count_iff.mpr
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (actualPureConveyorTerm_bound f g) (actualPureConveyorMajorant_summable f g hf hg)

def actualPureConveyorSkewL2 (f g:Finset Site→ℂ):ℂ :=
  (∫ B,actualPureConveyorTerm f g B ∂Measure.count)-star (∫ B,actualPureConveyorTerm g f B ∂Measure.count)

theorem actualPureConveyorSkewL2_finiteLeg (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (S:Finset (Finset Site)) (hs:∀ B∉S,g B=0):
    actualPureConveyorSkewL2 f g=formPSkew f g (finiteSkewDomain S):=by
  unfold actualPureConveyorSkewL2 formPSkew formP
  rw [count_integral_eq_tsum _ (actualPureConveyorTerm_integrable f g hf hg),count_integral_eq_tsum _ (actualPureConveyorTerm_integrable g f hg hf)]
  rw [tsum_eq_sum (s:=finiteSkewDomain S),tsum_eq_sum (s:=finiteSkewDomain S)]
  · rfl
  · intro B hB;unfold actualPureConveyorTerm
    have hB0:B∉S:=fun h=>hB (Finset.mem_union_left _ h)
    have hB1:successorCloud B∉S:=fun h=>hB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨successorCloud B,h,predecessor_successor_cloud B⟩))
    simp [hs _ hB0,hs _ hB1]
  · intro B hB;unfold actualPureConveyorTerm
    simp [hs B (fun h=>hB (Finset.mem_union_left _ h))]
theorem actualPureConveyorSkewL2_skew (f g:Finset Site→ℂ):actualPureConveyorSkewL2 g f= -star (actualPureConveyorSkewL2 f g):=by
  unfold actualPureConveyorSkewL2;rw [star_sub,star_star];ring

theorem actualPureConveyorSkewL2_radialTendsto (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (t:ℕ→ℝ) (ht:Tendsto t atTop (𝓝 0)) (hp:∀ k,0≤t k):
    Tendsto (fun k=>actualPureConveyorSkewL2 f (fun B=>radialSoft (t k) (g B))) atTop (𝓝 (actualPureConveyorSkewL2 f g)):=by
  let u:ℕ→Finset Site→ℂ:=fun k B=>radialSoft (t k) (g B)
  have hu:∀ B,Tendsto (fun k=>u k B) atTop (𝓝 (g B)):=fun B=>(radialSoft_tendsto (g B)).comp ht
  have hnorm:∀ k B,‖u k B‖^2≤‖g B‖^2:=by
    intro k B;change ‖radialSoft (t k) (g B)‖^2≤_
    rw [radialSoft_norm]
    exact (sq_le_sq₀ (le_max_right _ _) (norm_nonneg _)).mpr (max_le (sub_le_self _ (hp k)) (norm_nonneg _))
  have h1:Tendsto (fun k=>∫ B,actualPureConveyorTerm f (u k) B ∂Measure.count) atTop (𝓝 (∫ B,actualPureConveyorTerm f g B ∂Measure.count)):=by
    apply tendsto_integral_of_dominated_convergence (actualPureConveyorMajorant f g) (fun _=>Measurable.of_discrete.aestronglyMeasurable) (actualPureConveyorMajorant_integrable f g hf hg)
    · intro k;apply Filter.Eventually.of_forall;intro B
      exact (actualPureConveyorTerm_bound f (u k) B).trans (by unfold actualPureConveyorMajorant;gcongr;exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm k B))
    · apply Filter.Eventually.of_forall;intro B
      unfold actualPureConveyorTerm
      exact (hu B).star.mul tendsto_const_nhds
  have h2:Tendsto (fun k=>∫ B,actualPureConveyorTerm (u k) f B ∂Measure.count) atTop (𝓝 (∫ B,actualPureConveyorTerm g f B ∂Measure.count)):=by
    apply tendsto_integral_of_dominated_convergence (actualPureConveyorMajorant g f) (fun _=>Measurable.of_discrete.aestronglyMeasurable) (actualPureConveyorMajorant_integrable g f hg hf)
    · intro k;apply Filter.Eventually.of_forall;intro B
      exact (actualPureConveyorTerm_bound (u k) f B).trans (by unfold actualPureConveyorMajorant;gcongr <;> exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm k _))
    · apply Filter.Eventually.of_forall;intro B
      unfold actualPureConveyorTerm
      exact tendsto_const_nhds.mul ((hu (successorCloud B)).sub (hu B))
  exact h1.sub h2.star


theorem actualPureConveyorSkewRowEnergy (n:ℕ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hF:∀B,B.card≠n→f B=0) (hG:∀B,B.card≠n→g B=0):
    ENNReal.ofReal (‖actualPureConveyorSkewL2 f g‖^2)≤
      3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*conveyorRowsEnergy n g*conveyorRowsEnergy n f:=by
  let t:ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have ht:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hp:∀ k,0<t k:=fun k=>by unfold t;positivity
  have hlim:=actualPureConveyorSkewL2_radialTendsto f g hf hg t ht (fun k=>(hp k).le)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hlim.norm.pow 2))
  filter_upwards with k
  let F:=level_set_finite g hg (t k) (hp k)
  let u:Finset Site→ℂ:=fun B=>radialSoft (t k) (g B)
  have hs:∀ B∉F.toFinset,u B=0:=by
    intro B hB
    have hle:‖g B‖≤t k:=le_of_not_gt (fun hc=>hB (F.mem_toFinset.mpr hc))
    apply norm_eq_zero.mp
    unfold u
    rw [radialSoft_norm,max_eq_right (sub_nonpos.mpr hle)]
  have hc:∀ B∈F.toFinset,B.card=n:=by
    intro B hB;by_contra he
    have hgt:=F.mem_toFinset.mp hB
    change t k<‖g B‖ at hgt
    rw [hG B he,norm_zero] at hgt
    linarith [hp k]
  change ENNReal.ofReal (‖actualPureConveyorSkewL2 f u‖^2)≤_
  rw [actualPureConveyorSkewL2_finiteLeg f u hf (radialCut_l2 g hg _ (hp k).le) F.toFinset hs]
  exact (actualRowSkewOneL2Leg n f u F.toFinset hc hs hF hf).trans
    (mul_le_mul_right' (mul_le_mul_left' (radialCut_rowEnergy n g _ (hp k).le) _) _)

#print axioms actualPureConveyorSkewL2_finiteLeg
#print axioms actualPureConveyorSkewRowEnergy
end
end ASEPTwoPin
