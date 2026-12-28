import OseenActualScaledSpherical

open Real Set
noncomputable section
namespace OseenRecovery

abbrev ParamVec := Fin 9 → ℝ
def fromVec (x : ParamVec) : Params := ⟨x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8⟩
def cap (K : ℝ) (i : Fin 9) : ℝ :=
  if i=0 then 1/2 else if i=1 then 1 else if i=5 then 5/8 else K
def box (K : ℝ) : Set ParamVec := Icc (fun i => -cap K i) (cap K)
def vecExcess (x : ParamVec) : ℝ := excess (fromVec x) (x 0)
def zeroFrequency (x : ParamVec) : ParamVec := fun i => if i=0 then 0 else x i

theorem boxCompact (K : ℝ) : IsCompact (box K) := by
  exact isCompact_Icc

theorem boxAbs {K : ℝ} {x : ParamVec} (hx : x ∈ box K) (i : Fin 9) :
    |x i| ≤ cap K i := abs_le.mpr ⟨hx.1 i,hx.2 i⟩

theorem boxRadialPositive {K : ℝ} {x : ParamVec} (hx : x ∈ box K) :
    0 < R (fromVec x) (x 0) := by
  unfold R
  apply radialAmp_pos
  have hε : |x 0| ≤ 1/2 := by simpa [cap] using boxAbs hx (0:Fin 9)
  have hh : |x 1| ≤ 1 := by simpa [cap] using boxAbs hx (1:Fin 9)
  have hb : |x 5| ≤ 5/8 := by simpa [cap] using boxAbs hx (5:Fin 9)
  unfold B D fromVec
  simp only [abs_mul,abs_pow]
  have hh2 : |x 1|^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  calc
    _ ≤ (1/2 : ℝ)*(1^2*(5/8)*1) := by
      gcongr
      exact Real.abs_sin_le_one _
    _ < _ := by norm_num

theorem vecExcess_continuousOn (K : ℝ) : ContinuousOn vecExcess (box K) := by
  let s := box K
  have hB : ContinuousOn (fun x : ParamVec => B (fromVec x) (x 0)) s := by
    simp only [B,D,fromVec]; fun_prop
  have hBt : ContinuousOn (fun x : ParamVec => Bt (fromVec x) (x 0)) s := by
    simp only [Bt,Dt,fromVec]; fun_prop
  have hBθ : ContinuousOn (fun x : ParamVec => Bθ (fromVec x) (x 0)) s := by
    simp only [Bθ,fromVec]; fun_prop
  have hBαθ : ContinuousOn (fun x : ParamVec => Bαθ (fromVec x) (x 0)) s := by
    simp only [Bαθ,D,fromVec]; fun_prop
  have hα : ContinuousOn (fun x : ParamVec => α (fromVec x)) s := by
    simp only [α,fromVec]; fun_prop
  have hαt : ContinuousOn (fun x : ParamVec => αt (fromVec x)) s := by
    simp only [αt,fromVec]; fun_prop
  have hcα := Real.continuous_cos.comp_continuousOn hα
  have hsα := Real.continuous_sin.comp_continuousOn hα
  have hR : ContinuousOn (fun x : ParamVec => R (fromVec x) (x 0)) s := by
    exact (continuousOn_const.sub (hB.pow 2)).sqrt
  have hA : ContinuousOn (fun x : ParamVec => A (fromVec x) (x 0)) s := hR.mul hcα
  have hC : ContinuousOn (fun x : ParamVec => C (fromVec x) (x 0)) s := hR.mul hsα
  have hnz : ∀ x ∈ s, R (fromVec x) (x 0) ≠ 0 := fun x hx => (boxRadialPositive hx).ne'
  have hRt : ContinuousOn (fun x : ParamVec => Rt (fromVec x) (x 0)) s :=
    (hB.neg.mul hBt).div hR hnz
  have hBRθ : ContinuousOn (fun x : ParamVec => BRθ (fromVec x) (x 0)) s :=
    ((hB.pow 2).neg.mul hBθ).div hR hnz
  have hAt : ContinuousOn (fun x : ParamVec => At (fromVec x) (x 0)) s :=
    (hRt.mul hcα).sub ((hR.mul hsα).mul hαt)
  have hCt : ContinuousOn (fun x : ParamVec => Ct (fromVec x) (x 0)) s :=
    (hRt.mul hsα).add ((hR.mul hcα).mul hαt)
  have hBAθ : ContinuousOn (fun x : ParamVec => BAθ (fromVec x) (x 0)) s :=
    (hBRθ.mul hcα).sub ((hR.mul hsα).mul hBαθ)
  have hBCθ : ContinuousOn (fun x : ParamVec => BCθ (fromVec x) (x 0)) s :=
    (hBRθ.mul hsα).add ((hR.mul hcα).mul hBαθ)
  have hcot : ContinuousOn (fun x : ParamVec => (fromVec x).cotθ) s := (continuous_apply 8).continuousOn
  have hs : ContinuousOn (fun x : ParamVec => splay (fromVec x) (x 0)) s :=
    (((continuousOn_const.mul hA).sub hAt).add hBθ).add (hB.mul hcot)
  have hr : ContinuousOn (fun x : ParamVec => bendR (fromVec x) (x 0)) s :=
    (((hA.neg.mul hAt).add hBAθ).sub (hB.pow 2)).sub (hC.pow 2)
  have ht : ContinuousOn (fun x : ParamVec => bendθ (fromVec x) (x 0)) s :=
    (((hA.neg.mul hBt).add (hB.mul hBθ)).add (hA.mul hB)).sub ((hC.pow 2).mul hcot)
  have hf : ContinuousOn (fun x : ParamVec => bendφ (fromVec x) (x 0)) s :=
    (((hA.neg.mul hCt).add hBCθ).add (hA.mul hC)).add ((hB.mul hC).mul hcot)
  exact ((hs.pow 2).add (continuousOn_const.mul (((hr.pow 2).add (ht.pow 2)).add (hf.pow 2)))).sub continuousOn_const

theorem zeroFrequency_mem {K : ℝ} {x : ParamVec} (hx : x ∈ box K) :
    zeroFrequency x ∈ box K := by
  constructor <;> intro i <;> by_cases h : i=0
  · subst i; norm_num [zeroFrequency,cap]
  · simpa [zeroFrequency,h] using hx.1 i
  · subst i; norm_num [zeroFrequency,cap]
  · simpa [zeroFrequency,h] using hx.2 i

-- Uniform fixed-taper error along the genuine finite-frequency spherical density.
theorem uniformSphericalExcess (K η : ℝ) (hη : 0 < η) :
    ∃ δ>0, ∀ x ∈ box K, |x 0| < δ →
      |excess (fromVec x) (x 0) - (flatExcess (fromVec x)+curvature (fromVec x))| < η := by
  have huc := (boxCompact K).uniformContinuousOn_of_continuous (vecExcess_continuousOn K)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ,hδ,?_⟩
  intro x hx he
  have hdist : dist x (zeroFrequency x) < δ := by
    apply (dist_pi_lt_iff hδ).2
    intro i
    by_cases hi : i=0
    · subst i; simpa [zeroFrequency,Real.dist_eq] using he
    · simp [zeroFrequency,hi,hδ]
  have hh := h x hx (zeroFrequency x) (zeroFrequency_mem hx) hdist
  have hp : fromVec (zeroFrequency x) = fromVec x := by simp [fromVec,zeroFrequency]
  rw [Real.dist_eq] at hh
  have hzero : zeroFrequency x 0 = 0 := by simp [zeroFrequency]
  simpa only [vecExcess,hp,hzero,endpointExcess] using hh

#print axioms uniformSphericalExcess
end OseenRecovery
