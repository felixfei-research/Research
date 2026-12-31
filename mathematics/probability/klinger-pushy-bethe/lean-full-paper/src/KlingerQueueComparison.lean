import KlingerQueueHitting
import KlingerLeastRoot

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

def eventualHitProb (D C : ℕ) (p : ℝ≥0) (hp : p≤1) : ℝ :=
  ⨆ n : ℕ, hitProb D n C p hp

theorem hitProb_tendsto (D C : ℕ) (p : ℝ≥0) (hp : p≤1) :
    Tendsto (fun n=>hitProb D n C p hp) atTop (𝓝 (eventualHitProb D C p hp)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n=>hitProb_mono_succ D n C p hp))
  exact ⟨1,by rintro _ ⟨n,rfl⟩; exact (hitProb_bounds D n C p hp).2⟩

theorem eventualHitProb_bounds (D C : ℕ) (p : ℝ≥0) (hp : p≤1) :
    eventualHitProb D C p hp∈Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (hitProb_tendsto D C p hp)
    (Filter.Eventually.of_forall (fun n=>hitProb_bounds D n C p hp))

theorem eventualHitProb_zero (D : ℕ) (p : ℝ≥0) (hp : p≤1) :
    eventualHitProb D 0 p hp=1 := by
  exact tendsto_nhds_unique (hitProb_tendsto D 0 p hp)
    (by simpa only [hitProb_at_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)))

theorem eventualHitProb_step (D C : ℕ) (hC : 0<C) (p : ℝ≥0) (hp : p≤1) :
    eventualHitProb D C p hp=(1-(p:ℝ))*eventualHitProb D (C-1) p hp+
      (p:ℝ)*eventualHitProb D (C-1+D) p hp := by
  apply tendsto_nhds_unique ((hitProb_tendsto D C p hp).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,hitProb_succ D _ C hC p hp] using
    ((tendsto_const_nhds.mul (hitProb_tendsto D (C-1) p hp)).add
      (tendsto_const_nhds.mul (hitProb_tendsto D (C-1+D) p hp)))

theorem queue_compare_finite (D M : ℕ) {p : ℝ} (hp : p∈Icc 0 1) (hρ : p<1)
    (f : ℕ→ℝ) (h0 : f 0≤0) (hM : ∀ n≥M, f n≤0)
    (hstep : ∀ n>0, f n≤(1-p)*f (n-1)+p*f (n-1+D)) :
    ∀ n, f n≤0 := by
  classical
  by_cases hM0:M=0
  · exact fun n=>hM n (by omega)
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (Finset.range M) f
    (Finset.nonempty_range_iff.mpr hM0)
  have hpos : f a≤0 := by
    by_contra! hn
    have hle (n : ℕ) : f n≤f a := by
      by_cases h:n<M
      · exact hmax n (Finset.mem_range.mpr h)
      · exact (hM n (by omega)).trans hn.le
    have hback (n : ℕ) (h : 0<n) (he : f n=f a) : f (n-1)=f a := by
      have h1 := hstep n h
      have h2 := hle (n-1)
      have h3 := hle (n-1+D)
      rw [he] at h1
      have hh : (1-p)*(f a-f (n-1))≤0 := by nlinarith only [h1,mul_nonneg hp.1 (sub_nonneg.mpr h3)]
      have hh2 := nonpos_of_mul_nonpos_right hh (sub_pos.mpr hρ)
      linarith
    have hall : ∀ n≤a, f (a-n)=f a := by
      intro n hn'
      induction n with
      | zero => simp
      | succ n ih =>
        have he := hback (a-n) (by omega) (ih (by omega))
        have heq : a-(n+1)=a-n-1 := by omega
        rwa [heq]
    have hz := hall a le_rfl
    simp at hz
    linarith
  intro n
  by_cases hn:n<M
  · exact (hmax n (Finset.mem_range.mpr hn)).trans hpos
  · exact hM n (by omega)

#print axioms hitProb_tendsto
#print axioms eventualHitProb_step
#print axioms queue_compare_finite
end PushyBethe
