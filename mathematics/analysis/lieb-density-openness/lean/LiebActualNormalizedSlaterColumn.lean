import LiebActualNormalizedSlaterStrong

/-! Actual differentiated Slater columns: derivative along an arbitrary
particle coordinate path and continuity of that very normalized
derivative. The value and gradient are the same determinant expressions
as used in the paper's Lemma 3. -/
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_raw_slater_column_derivative
    {X : Type*} {N : ℕ} (u du : Fin N→X→ℂ) (i : Fin N)
    (x : Fin N→X) (p : ℝ→X) (t : ℝ)
    (h : ∀ k,HasDerivAt (fun z=>u k (p z)) (du k (p t)) t) :
    HasDerivAt (fun z=>rawSlater u (Function.update x i (p z)))
      (changedColumnSlater i u du (Function.update x i (p t))) t := by
  classical
  let F (σ : Equiv.Perm (Fin N)) (z : ℝ) :=
    permSignC σ*(u (σ i) (p z)*∏ j∈(Finset.univ : Finset (Fin N))\{i},u (σ j) (x j))
  let D (σ : Equiv.Perm (Fin N)) :=
    permSignC σ*(du (σ i) (p t)*∏ j∈(Finset.univ : Finset (Fin N))\{i},u (σ j) (x j))
  have hD (σ) : HasDerivAt (F σ) (D σ) t :=
    ((h (σ i)).mul_const _).const_mul _
  have hDeriv := HasDerivAt.sum (u:=Finset.univ) (fun σ _=>hD σ)
  have hF : (fun z=>rawSlater u (Function.update x i (p z)))=∑ σ,F σ := by
    funext z
    rw [Finset.sum_apply]
    unfold rawSlater
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [Matrix.of_apply, F,permSignC]
    congr 1
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j≠i := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [Function.update_of_ne hji]
  have hE : changedColumnSlater i u du (Function.update x i (p t))=∑ σ,D σ := by
    unfold changedColumnSlater columnSlater
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [Matrix.of_apply,D,permSignC]
    congr 1
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i),if_pos rfl,Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j≠i := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [if_neg hji,Function.update_of_ne hji]
  rw [hF,hE]
  exact hDeriv

def normalizedHarrimanColumnDerivative {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (n : ℕ)
    (f df : ℝ×Y→ℝ) (v : ℝ) (i : Fin (n+1)) (x : Fin (n+1)→ℝ×Y) : ℂ :=
  harrimanSlaterScale m n*changedColumnSlater i (harrimanOrbital a m (n+1) f)
    (fun k x=>harrimanOrbitalDerivative a m (n+1) f k x (df x) v) x

theorem actual_normalized_harriman_column_derivative
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (ha : Continuous a)
    (hI : Integrable (fun t=>(a t)^2)) (n : ℕ) (f df : ℝ×Y→ℝ)
    (i : Fin (n+1)) (x : Fin (n+1)→ℝ×Y) (p : ℝ→ℝ×Y) (t v : ℝ)
    (hF : HasDerivAt (fun z=>f (p z)) (df (p t)) t)
    (hV : HasDerivAt (fun z=>(p z).1) v t) :
    HasDerivAt (fun z=>normalizedHarrimanSlater a m n f (Function.update x i (p z)))
      (normalizedHarrimanColumnDerivative a m n f df v i (Function.update x i (p t))) t := by
  have h (k : Fin (n+1)) :=
    actual_harriman_orbital_derivative a m ha hI (n+1) f k p t (df (p t)) v hF hV
  exact (actual_raw_slater_column_derivative (harrimanOrbital a m (n+1) f)
    (fun k x=>harrimanOrbitalDerivative a m (n+1) f k x (df x) v) i x p t h).const_mul (harrimanSlaterScale m n)

theorem actual_normalized_harriman_column_strong
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) [SigmaFinite μ] (n : ℕ)
    (a : ℕ→ℝ→ℝ) (a0 : ℝ→ℝ) (m : ℕ→ℝ) (m0 : ℝ) (hM : Tendsto m atTop (𝓝 m0))
    (f df : ℕ→ℝ×Y→ℝ) (f0 df0 : ℝ×Y→ℝ) (v : ℝ) (i : Fin (n+1))
    (huM : ∀ l k,Measurable (harrimanOrbital (a l) (m l) (n+1) (f l) k))
    (hwM : ∀ k,Measurable (harrimanOrbital a0 m0 (n+1) f0 k))
    (hduM : ∀ l k,Measurable (fun x=>harrimanOrbitalDerivative (a l) (m l) (n+1) (f l) k x (df l x) v))
    (hdwM : ∀ k,Measurable (fun x=>harrimanOrbitalDerivative a0 m0 (n+1) f0 k x (df0 x) v))
    (huI : ∀ l k,Integrable (fun x=>‖harrimanOrbital (a l) (m l) (n+1) (f l) k x‖^2) μ)
    (hwI : ∀ k,Integrable (fun x=>‖harrimanOrbital a0 m0 (n+1) f0 k x‖^2) μ)
    (hduI : ∀ l k,Integrable (fun x=>‖harrimanOrbitalDerivative (a l) (m l) (n+1) (f l) k x (df l x) v‖^2) μ)
    (hdwI : ∀ k,Integrable (fun x=>‖harrimanOrbitalDerivative a0 m0 (n+1) f0 k x (df0 x) v‖^2) μ)
    (hS : ∀ k,Tendsto (fun l=>∫ x,‖harrimanOrbital (a l) (m l) (n+1) (f l) k x-
      harrimanOrbital a0 m0 (n+1) f0 k x‖^2 ∂μ) atTop (𝓝 0))
    (hDS : ∀ k,Tendsto (fun l=>∫ x,‖harrimanOrbitalDerivative (a l) (m l) (n+1) (f l) k x (df l x) v-
      harrimanOrbitalDerivative a0 m0 (n+1) f0 k x (df0 x) v‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun l=>∫ x : Fin (n+1)→ℝ×Y,‖normalizedHarrimanColumnDerivative (a l) (m l) n (f l) (df l) v i x-
      normalizedHarrimanColumnDerivative a0 m0 n f0 df0 v i x‖^2 ∂(Measure.pi (fun _=>μ))) atTop (𝓝 0) := by
  unfold normalizedHarrimanColumnDerivative changedColumnSlater
  apply actual_scaled_column_slater_strong
  · intro l j k; by_cases h:j=i <;> simp [h,huM,hduM]
  · intro j k; by_cases h:j=i <;> simp [h,hwM,hdwM]
  · intro l j k; by_cases h:j=i <;> simp [h,huI,hduI]
  · intro j k; by_cases h:j=i <;> simp [h,hwI,hdwI]
  · intro j k; by_cases h:j=i <;> simp [h,hS,hDS]
  · exact actual_harrimanSlaterScale_tendsto m m0 n hM

#print axioms actual_raw_slater_column_derivative
#print axioms actual_normalized_harriman_column_derivative
#print axioms actual_normalized_harriman_column_strong
end
end LiebFiniteSpinSewing
