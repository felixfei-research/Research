import RKFixedFieldPadding
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace NNReal
namespace RKFullPaper
noncomputable section
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

theorem pad_field_smooth (f : ℝ×E→E) (b : K→ℝ) (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (padField f b) := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ E K
  have hP : ContDiff ℝ 1 (fun z : ℝ×Pad E K => P z.2) := P.contDiff.comp contDiff_snd
  have hfst : ContDiff ℝ 1 (fun z : ℝ×Pad E K => z.2.fst) := contDiff_fst.comp hP
  have hsnd : ContDiff ℝ 1 (fun z : ℝ×Pad E K => z.2.snd) := contDiff_snd.comp hP
  have hF : ContDiff ℝ 1 (fun z : ℝ×Pad E K => f (z.1,z.2.fst)) := hf.comp (contDiff_fst.prodMk hfst)
  have hB := hb.comp hsnd
  let I : E →L[ℝ] Pad E K := P.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E K)
  exact I.contDiff.comp (hB.smul hF)

theorem pad_field_semibounded (f : ℝ×E→E) (b : K→ℝ) (hf : ∀ t x, ⟪x,f (t,x)⟫_ℝ≤0) (hb : ∀ x,0≤b x) :
    ∀ t x, ⟪x,padField f b (t,x)⟫_ℝ≤0 := by
  intro t x
  change ⟪x,WithLp.toLp 2 (b x.snd • f (t,x.fst),(0:K))⟫_ℝ ≤ 0
  rw [WithLp.prod_inner_apply]
  change ⟪x.fst,b x.snd • f (t,x.fst)⟫_ℝ + ⟪x.snd,(0:K)⟫_ℝ ≤ 0
  simp only [inner_zero_right,add_zero,real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (hb _) (hf _ _)

theorem compact_field_norm_bound (f : ℝ×E→E) (hc : Continuous f) (hcomp : HasCompactSupport f) :
    ∃ M : ℝ, 0≤M ∧ ∀ z, ‖f z‖≤M := by
  obtain ⟨R,hR⟩ := (hcomp.image hc).isBounded.subset_closedBall (0:E)
  refine ⟨max R 0,le_max_right _ _,fun z=>?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (by simpa using hR (mem_image_of_mem f hz) : ‖f z‖≤R).trans (le_max_left _ _)
  · have he : f z=0 := image_eq_zero_of_notMem_tsupport hz
    simp [he]

theorem pad_field_lipschitz (f : ℝ×E→E) (b : K→ℝ) (l k : ℝ≥0) (M : ℝ)
    (hf : LipschitzWith l f) (hb : LipschitzWith k b) (hM : 0≤M) (hF : ∀ z, ‖f z‖≤M)
    (hb0 : ∀ x,0≤b x) (hb1 : ∀ x,b x≤1) (L : ℝ≥0) (hL : (l:ℝ)+(k:ℝ)*M≤L) :
    LipschitzWith L (padField f b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have hx : ‖x.1-y.1‖≤‖x-y‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hxy : ‖x.2-y.2‖≤‖x-y‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hfst : ‖x.2.fst-y.2.fst‖≤‖x-y‖ := (WithLp.norm_fst_le E (x.2-y.2)).trans hxy
  have hsnd : ‖x.2.snd-y.2.snd‖≤‖x-y‖ := (WithLp.norm_snd_le E (x.2-y.2)).trans hxy
  have hdiff : ‖f (x.1,x.2.fst)-f (y.1,y.2.fst)‖≤(l:ℝ)*‖x-y‖ := by
    have h := hf.dist_le_mul (x.1,x.2.fst) (y.1,y.2.fst)
    rw [dist_eq_norm,dist_eq_norm,Prod.norm_def] at h
    exact h.trans (mul_le_mul_of_nonneg_left (max_le hx hfst) l.coe_nonneg)
  have hbd : |b x.2.snd - b y.2.snd|≤(k:ℝ)*‖x-y‖ := by
    have h:=hb.dist_le_mul x.2.snd y.2.snd
    rw [Real.dist_eq,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsnd k.coe_nonneg)
  rw [show padField f b x-padField f b y = embed (b x.2.snd • f (x.1,x.2.fst)-b y.2.snd • f (y.1,y.2.fst)) by simp [padField,embed,map_sub],embed_norm]
  rw [show b x.2.snd • f (x.1,x.2.fst)-b y.2.snd • f (y.1,y.2.fst) =
    b x.2.snd • (f (x.1,x.2.fst)-f (y.1,y.2.fst))+(b x.2.snd-b y.2.snd) • f (y.1,y.2.fst) by rw [smul_sub,sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb0 _),Real.norm_eq_abs]
  have h1 := (mul_le_of_le_one_left (norm_nonneg (f (x.1,x.2.fst)-f (y.1,y.2.fst))) (hb1 x.2.snd)).trans hdiff
  have h2 := mul_le_mul hbd (hF (y.1,y.2.fst)) (norm_nonneg _) (by positivity : 0≤(k:ℝ)*‖x-y‖)
  rw [dist_eq_norm]
  calc
    _ ≤ (l:ℝ)*‖x-y‖+(k:ℝ)*‖x-y‖*M := add_le_add h1 h2
    _ = ((l:ℝ)+(k:ℝ)*M)*‖x-y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)

end
end RKFullPaper
#print axioms RKFullPaper.pad_field_lipschitz
#print axioms RKFullPaper.pad_field_smooth
