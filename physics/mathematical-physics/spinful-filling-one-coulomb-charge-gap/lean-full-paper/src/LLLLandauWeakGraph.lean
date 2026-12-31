import LLLLandauWeakTest
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped InnerProductSpace Topology

def landauPair {L : ℝ} (g : ℝ × ℝ → ℂ) (u : LandauL2 L) : ℂ :=
  ⟪landauToLp L (fun p => star (g p)),u⟫_ℂ

theorem landau_pair_continuous {L : ℝ} (g : ℝ × ℝ → ℂ) :
    Continuous (landauPair (L:=L) g) := continuous_const.inner continuous_id

theorem landau_pair_integral {L : ℝ} {g : ℝ × ℝ → ℂ} (hg : Continuous g) (u : LandauL2 L) :
    landauPair g u=∫ p, g p*u p ∂landauSquareMeasure L := by
  unfold landauPair
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [landau_ToLp_ae (landau_square_memLp hg.star L)] with p hp
  simp only [hp, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

theorem landau_pair_actual {L : ℝ} {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    landauPair g (landauToLp L f) = ∫ p, g p*f p ∂landauSquareMeasure L := by
  rw [landau_pair_integral hg]
  exact integral_congr_ae ((landau_ToLp_ae (landau_square_memLp hf L)).mono fun p h=>by simp only [h])

def landauMagTest (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := -landauDy g p + I*(p.1:ℂ)*g p

theorem landau_mag_test_cont {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) :
    Continuous (landauMagTest g) := by
  unfold landauMagTest
  exact ((landau_partial_y_contDiff hg).continuous.neg).add
    ((continuous_const.mul (Complex.ofRealCLM.continuous.comp continuous_fst)).mul hg.continuous)

theorem landau_weak_magY_smooth {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) {L : ℝ} (hL : 0≤L)
    (hb : ∀ x, g (x,L)=0 ∧ g (x,0)=0) :
    (∫ p, g p*landauMagY f p ∂landauSquareMeasure L) =
      ∫ p, landauMagTest g p*f p ∂landauSquareMeasure L := by
  have A := landau_weak_Dy_smooth hf hg hL hb
  let H : ℝ × ℝ → ℂ := fun p => I*(p.1:ℂ)*g p*f p
  have HI : Integrable H (landauSquareMeasure L) := landau_square_integrable
    (((continuous_const.mul (Complex.ofRealCLM.continuous.comp continuous_fst)).mul hg.continuous).mul hf.continuous) L
  have E : (fun p=>g p*landauMagY f p) = fun p => g p*landauDy f p + H p := by
    funext p; simp [landauMagY,magneticY,H]; ring
  have F : (fun p=>landauMagTest g p*f p) = fun p => -(landauDy g p*f p) + H p := by
    funext p; simp [landauMagTest,H]; ring
  rw [E,F,integral_add (landau_square_integrable (hg.continuous.mul (landau_partial_y_contDiff hf).continuous) L) HI,
    integral_add (landau_square_integrable ((landau_partial_y_contDiff hg).continuous.mul hf.continuous).neg L) HI,
    integral_neg,A]

theorem landau_weak_Dx_graph {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    {L : ℝ} (hL : 0≤L) (hb : ∀ y, g (L,y)=0 ∧ g (0,y)=0)
    {z : LandauAmbient L} (hz : z∈landauH1 L) :
    landauPair g z.2.1 = -landauPair (landauDx g) z.1 := by
  let S : Set (LandauAmbient L) := {z| landauPair g z.2.1 = -landauPair (landauDx g) z.1}
  have hc : IsClosed S := isClosed_eq
    ((landau_pair_continuous g).comp (continuous_fst.comp continuous_snd))
    (((landau_pair_continuous (landauDx g)).comp continuous_fst).neg)
  apply (closure_minimal (s:=landauCore L) (t:=S) ?_ hc) hz
  rintro _ ⟨f,hf,ht,rfl⟩
  change landauPair g (landauToLp L (landauDx f)) = -landauPair (landauDx g) (landauToLp L f)
  rw [landau_pair_actual (landau_partial_x_contDiff hf).continuous hg.continuous,
    landau_pair_actual hf.continuous (landau_partial_x_contDiff hg).continuous]
  exact landau_weak_Dx_smooth hf hg hL hb

theorem landau_weak_magY_graph {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    {L : ℝ} (hL : 0≤L) (hb : ∀ x, g (x,L)=0 ∧ g (x,0)=0)
    {z : LandauAmbient L} (hz : z∈landauH1 L) :
    landauPair g z.2.2 = landauPair (landauMagTest g) z.1 := by
  let S : Set (LandauAmbient L) := {z| landauPair g z.2.2 = landauPair (landauMagTest g) z.1}
  have hc : IsClosed S := isClosed_eq
    ((landau_pair_continuous g).comp (continuous_snd.comp continuous_snd))
    ((landau_pair_continuous (landauMagTest g)).comp continuous_fst)
  apply (closure_minimal (s:=landauCore L) (t:=S) ?_ hc) hz
  rintro _ ⟨f,hf,ht,rfl⟩
  change landauPair g (landauToLp L (landauMagY f)) = landauPair (landauMagTest g) (landauToLp L f)
  rw [landau_pair_actual (landau_magY_cont hf) hg.continuous,
    landau_pair_actual hf.continuous (landau_mag_test_cont hg)]
  exact landau_weak_magY_smooth hf hg hL hb

#print axioms landau_pair_integral
#print axioms landau_weak_Dx_graph
#print axioms landau_weak_magY_graph
end
end LLLCharge
