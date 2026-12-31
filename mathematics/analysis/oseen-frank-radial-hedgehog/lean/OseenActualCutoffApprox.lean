import OseenActualCutoffHardyBound
open MeasureTheory Filter Set
noncomputable section
namespace OseenStability
open OseenRecovery

def cutField (n:ℕ) (v:V→V) (x:V):V :=fun i=>cutoff n x*v x i

theorem cutoff_L2 (f:V→ℝ) (hf:L2mem f) :
    L2Converges (fun n x=>cutoff n x*f x) f := by
  have hmem(n:ℕ):L2mem (fun x=>cutoff n x*f x):=
    l2_mul_bounded f _ hf (cutoff_smooth n).continuous.aestronglyMeasurable 1 (by norm_num)
      (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (cutoffBounds n x).1];exact (cutoffBounds n x).2))
  apply L2Converges.of_dominated _ _ (fun x=>(f x)^2) hmem hf hf.integrable_sq
  · intro n;apply Eventually.of_forall;intro x
    have ha:=cutoffBounds n x
    have he: (cutoff n x*f x-f x)^2=(1-cutoff n x)^2*(f x)^2 := by ring
    rw [he]
    have hb:(1-cutoff n x)^2≤1 := by nlinarith only [ha.1,ha.2,mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
    simpa using mul_le_mul_of_nonneg_right hb (sq_nonneg (f x))
  · filter_upwards [nonzeroAE] with x hx
    have he: (fun n=>cutoff n x*f x)=ᶠ[atTop]fun _=>f x := by
      filter_upwards [cutoffEventuallyOne x hx] with n hn
      rw [hn.1,one_mul]
    exact tendsto_const_nhds.congr' he.symm

theorem cutoff_grad_term (f:V→ℝ) (hf:Continuous f) (hs:HasCompactSupport f)
    (hball:tsupport f⊆Ball) (j:Fin 3) :
    L2Converges (fun n x=>pd (cutoff n) j x*f x) (fun _=>0) := by
  obtain ⟨C,hC,hCb⟩:=cutoff_hardy_bound (basis j)
  obtain ⟨M,hM⟩:=hs.exists_bound_of_continuous hf
  have hM0:0≤M:=(norm_nonneg _).trans (hM 0)
  have hmem(n:ℕ):L2mem (fun x=>pd (cutoff n) j x*f x):=mem_l2_cont_compact _
    (((cutoff_smooth n).continuous_fderiv (by norm_num) |>.clm_apply continuous_const).mul hf) hs.mul_left
  have hb:Integrable (Ball.indicator (fun x=>(C*M)^2/4*radialPenalty x)) := by
    exact (integrable_indicator_iff ballMeasurable).2 ((radialPenaltyIntegrable).const_mul _)
  apply L2Converges.of_dominated _ _ _ hmem (MemLp.zero) hb
  · intro n;filter_upwards [nonzeroAE] with x hx
    change (pd (cutoff n) j x*f x-0)^2≤_
    rw [sub_zero]
    by_cases h:x∈Ball
    · rw [indicator_of_mem h]
      have hr:=radius_pos x hx
      have h1:=hCb n x hx
      have h2:=hM x
      rw [Real.norm_eq_abs] at h2
      have h3:|pd (cutoff n) j x*f x|≤C/radius x*M := by
        rw [abs_mul]
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have h4:(pd (cutoff n) j x*f x)^2≤(C/radius x*M)^2:=sq_le_sq.mpr (by simpa [abs_of_nonneg (show 0≤C/radius x*M by positivity)] using h3)
      calc
        _ ≤ (C/radius x*M)^2:=h4
        _ = _ := by unfold radialPenalty;change _ = (C*M)^2/4*(4/radius x^2);field_simp
    · rw [indicator_of_notMem h]
      have hz:f x=0:=(notMem_tsupport_iff_eventuallyEq.mp (fun hx=>h (hball hx))).eq_of_nhds
      simp [hz]
  · filter_upwards [nonzeroAE] with x hx
    have he: (fun n=>pd (cutoff n) j x*f x)=ᶠ[atTop]fun _=>0 := by
      filter_upwards [cutoffEventuallyOne x hx] with n hn
      unfold pd
      rw [hn.2 (basis j),zero_mul]
    exact tendsto_const_nhds.congr' he.symm

theorem cutField_jet (v:V→V) (hv:∀ i,Differentiable ℝ (fun x=>v x i)) (n:ℕ) (x:V) (i j:Fin 3):
    jet (cutField n v) x i j=cutoff n x*jet v x i j+pd (cutoff n) j x*v x i := by
  unfold jet pd cutField
  change fderiv ℝ (cutoff n * (fun y=>v y i)) x (basis j)=_
  rw [fderiv_mul ((cutoff_smooth n).differentiable (by norm_num) x) (hv i x)]
  simp [smul_eq_mul]
  ring

#print axioms cutoff_L2
#print axioms cutoff_grad_term
end OseenStability
