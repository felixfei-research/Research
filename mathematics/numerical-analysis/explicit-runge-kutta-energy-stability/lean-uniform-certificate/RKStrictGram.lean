import RKSharpInterpolation
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter
namespace RKUniform
open scoped BigOperators InnerProductSpace Topology
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def radialAmplitude (A : Tableau n) (h : ℝ) (d : Fin n → ℝ) (δ : ℝ) (i : Fin n) : ℝ :=
  d i / (1+h*δ^2*∑ j : Fin n, if _hj : j.val < i.val then A.a i j * radialAmplitude A h d δ j else 0)
termination_by i.val

theorem radialAmplitude_full (A : Tableau n) (h : ℝ) (d : Fin n → ℝ) (δ : ℝ) (i : Fin n) :
    radialAmplitude A h d δ i = d i/(1+h*δ^2*∑ j,A.a i j*radialAmplitude A h d δ j) := by
  conv_lhs => rw [radialAmplitude]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [A.explicit i j (Nat.le_of_not_gt hj),zero_mul]

theorem radialAmplitude_cont (A : Tableau n) (h : ℝ) (d : Fin n → ℝ) (i : Fin n) :
    ContinuousAt (fun δ => radialAmplitude A h d δ i) 0 := by
  have he : (fun δ => radialAmplitude A h d δ i) =
      fun δ => d i/(1+h*δ^2*∑ j : Fin n,
        if _hj : j.val < i.val then A.a i j*radialAmplitude A h d δ j else 0) := by
    funext δ
    rw [radialAmplitude]
  rw [he]
  apply continuousAt_const.div _ (by norm_num)
  apply continuousAt_const.add
  apply ContinuousAt.mul (by fun_prop)
  classical
  let f (j : Fin n) (δ : ℝ) :=
    if j.val < i.val then A.a i j*radialAmplitude A h d δ j else 0
  have hf (j : Fin n) : ContinuousAt (f j) 0 := by
    by_cases hj : j < i
    · have hlt : j.val < i.val := hj
      simpa [f,hj] using (continuousAt_const (x := (0:ℝ)) (y := A.a i j)).mul (radialAmplitude_cont A h d j)
    · simpa [f,hj] using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))
  have hsum (s : Finset (Fin n)) : ContinuousAt (fun δ => ∑ j ∈ s, f j δ) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using (hf j).add ih
  exact hsum Finset.univ
termination_by i.val

def rayStageVec (A : Tableau n) (p : Fin n → H) (i : Fin n) : H :=
  ∑ j, A.a i j • p j
def dissNumerator (A : Tableau n) (h : ℝ) (p : Fin n → H) (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  r i - h * ⟪rayStageVec A p i,p i⟫_ℝ
def witnessSlope (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) : H :=
  δ • p i + (δ^2*radialAmplitude A h (dissNumerator A h p r) δ i) • u
def witnessState (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) : H :=
  u + h • ∑ j,A.a i j • witnessSlope A h u p r δ j

theorem witnessState_decompose (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) :
    witnessState A h u p r δ i =
      (1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j) • u
        + (h*δ) • rayStageVec A p i := by
  unfold witnessState witnessSlope rayStageVec
  simp_rw [smul_add,Finset.sum_add_distrib,smul_smul,add_smul,one_smul]
  have ha : (∑ j, (A.a i j * (δ^2*radialAmplitude A h (dissNumerator A h p r) δ j)) • u) =
      (δ^2 * (∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j)) • u := by
    rw [Finset.mul_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hb : (∑ j, (A.a i j * δ) • p j) = δ • ∑ j, A.a i j • p j := by
    rw [Finset.smul_sum]
    simp_rw [smul_smul,mul_comm δ]
  rw [ha,hb,smul_add,smul_smul,smul_smul]
  have hc : h*(δ^2 * (∑ j, A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j)) =
      h*δ^2*(∑ j, A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j) := by ring
  rw [hc]
  abel

theorem witnessDissipation_exact (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (hu : ‖u‖ = 1) (hp : ∀ j, ⟪u,p j⟫_ℝ=0) (δ : ℝ) (i : Fin n)
    (hn : 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j ≠ 0) :
    ⟪witnessState A h u p r δ i,witnessSlope A h u p r δ i⟫_ℝ = δ^2 * r i := by
  have hup : ⟪rayStageVec A p i,u⟫_ℝ = 0 := by
    rw [real_inner_comm u _,rayStageVec,inner_sum]
    simp [real_inner_smul_right,hp]
  have huu : ⟪u,u⟫_ℝ = 1 := by simp [real_inner_self_eq_norm_sq,hu]
  rw [witnessState_decompose,witnessSlope]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hp i,hup,huu,mul_zero,zero_add,add_zero,mul_one]
  rw [radialAmplitude_full A h (dissNumerator A h p r) δ i]
  -- Isolate the denominator; its repeated unexpanded occurrence is shared.
  set D : ℝ := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j with hD
  unfold dissNumerator
  field_simp [hn] <;> ring


def normalizedSlope (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) : H :=
  p i + (δ * radialAmplitude A h (dissNumerator A h p r) δ i) • u

theorem normalizedSlope_cont (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ) (i : Fin n) :
    ContinuousAt (fun δ => normalizedSlope A h u p r δ i) 0 := by
  exact continuousAt_const.add ((continuousAt_id.mul (radialAmplitude_cont A h _ i)).smul continuousAt_const)

@[simp] theorem normalizedSlope_zero (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (i : Fin n) : normalizedSlope A h u p r 0 i = p i := by
  simp [normalizedSlope]

theorem witnessSlope_normalize (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (δ : ℝ) (i : Fin n) :
    witnessSlope A h u p r δ i = δ • normalizedSlope A h u p r δ i := by
  rw [witnessSlope,normalizedSlope,smul_add,smul_smul]
  congr 2
  ring

theorem witnessState_normalize_diff (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (δ : ℝ) (i j : Fin n) :
    witnessState A h u p r δ i-witnessState A h u p r δ j =
      δ • (h • (rayStageVec A (normalizedSlope A h u p r δ) i -
        rayStageVec A (normalizedSlope A h u p r δ) j)) := by
  simp_rw [witnessState,witnessSlope_normalize,rayStageVec,Finset.smul_sum,smul_sub,smul_smul]
  have hc (a : ℝ) : h*(a*δ)=δ*(h*a) := by ring
  simp_rw [hc,Finset.smul_sum,smul_smul,mul_assoc]
  abel

theorem norm_growth_normalize (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (hu : ‖u‖=1) (hp : ∀ i, ⟪u,p i⟫_ℝ=0) (δ : ℝ)
    (hn : ∀ i, 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j ≠ 0) :
    ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖^2-‖u‖^2 =
      δ^2*(2*h*(∑ i,A.b i*r i) - h^2 * pairing (fun i j => m A.a A.b i j)
        (normalizedSlope A h u p r δ)) := by
  rw [energy]
  change 2*h*(∑ i,A.b i*⟪witnessState A h u p r δ i,witnessSlope A h u p r δ i⟫_ℝ) -
      h^2*(∑ i,∑ j,m A.a A.b i j*⟪witnessSlope A h u p r δ i,witnessSlope A h u p r δ j⟫_ℝ) = _
  simp_rw [witnessDissipation_exact A h u p r hu hp δ _ (hn _)]
  have hD (i : Fin n) : (∑ j,m A.a A.b i j*⟪witnessSlope A h u p r δ i,witnessSlope A h u p r δ j⟫_ℝ) =
      δ^2*∑ j,m A.a A.b i j*⟪normalizedSlope A h u p r δ i,normalizedSlope A h u p r δ j⟫_ℝ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [witnessSlope_normalize,witnessSlope_normalize,real_inner_smul_left,real_inner_smul_right]
    ring
  have hR : (∑ i,A.b i*(δ^2*r i)) = δ^2*∑ i,A.b i*r i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hD,hR,← Finset.mul_sum]
  unfold pairing
  ring


theorem ca_finite_sum {X : Type*} [TopologicalSpace X] {Y : Type*} [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {J : Type*} [Fintype J] (f : J → X → Y)
    (x : X) (hf : ∀ j, ContinuousAt (f j) x) :
    ContinuousAt (fun y => ∑ j,f j y) x := by
  classical
  have hg (s : Finset J) : ContinuousAt (fun y => ∑ j ∈ s, f j y) x := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const (x:=x) (y:=(0:Y)))
    | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (hf j).add ih
  exact hg Finset.univ

theorem normalizedGrowth_positive (A : Tableau n) (h : ℝ) (u : H)
    (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1) (hp : ∀ i, ⟪u,p i⟫_ℝ=0)
    (hG : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖u‖ < ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖ := by
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  have hcD (i : Fin n) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    apply ca_finite_sum
    intro j
    exact continuousAt_const.mul (radialAmplitude_cont A h _ j)
  have hDi (i : Fin n) : ∀ᶠ δ in nhds (0:ℝ), D δ i ≠ 0 :=
    (hcD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  have hDs : ∀ᶠ δ in nhds (0:ℝ), ∀ i, D δ i ≠ 0 := Filter.eventually_all.mpr hDi
  let v (δ : ℝ) (i : Fin n) := normalizedSlope A h u p r δ i
  let F δ := 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) (v δ)
  have hF : ContinuousAt F 0 := by
    apply continuousAt_const.sub (continuousAt_const.mul _)
    unfold pairing
    apply ca_finite_sum
    intro i
    apply ca_finite_sum
    intro j
    apply continuousAt_const.mul
    exact (normalizedSlope_cont A h u p r i).inner (normalizedSlope_cont A h u p r j)
  have hFp : ∀ᶠ δ in nhds (0:ℝ), 0 < F δ :=
    hF.eventually (Ioi_mem_nhds (by simpa [F,v] using hG))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hDs,mem_nhdsWithin_of_mem_nhds hFp] with δ hδ hn hpos
  have hd : 0 < δ := hδ
  have hh := norm_growth_normalize A h u p r hu hp δ hn
  change _ = δ^2*F δ at hh
  have hsq := mul_pos (sq_pos_of_pos hd) hpos
  nlinarith [norm_nonneg u,norm_nonneg (u+h • ∑ i,A.b i • witnessSlope A h u p r δ i)]
#print axioms normalizedGrowth_positive
#print axioms norm_growth_normalize
#print axioms radialAmplitude_cont
#print axioms witnessDissipation_exact
end
end RKUniform
open Filter Set Metric MeasureTheory
namespace RKUniform
open scoped BigOperators InnerProductSpace ContDiff NNReal Topology
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem strict_gram_vectors_grow_actual_step
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (A : Tableau n) (t h Λ : ℝ) (hh : 0 < h) (hΛ : 0 < Λ)
    (u : H) (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1)
    (horth : ∀ i, ⟪u,p i⟫_ℝ=0) (hr : ∀ i, r i≤0)
    (hstrict : ∀ i j, i≠j → A.c i=A.c j →
      ‖p i-p j‖ < Λ*‖h • (rayStageVec A p i-rayStageVec A p j)‖)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧ (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
       (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ Λ*‖x-y‖) ∧
       ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  classical
  let X (δ : ℝ) := witnessState A h u p r δ
  let K (δ : ℝ) := witnessSlope A h u p r δ
  let V (δ : ℝ) := normalizedSlope A h u p r δ
  let Z (δ : ℝ) (i j : Fin n) := h • (rayStageVec A (V δ) i-rayStageVec A (V δ) j)
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  let F := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ A.c e.1 = A.c e.2}
  have hV (i) : ContinuousAt (fun δ => V δ i) 0 := normalizedSlope_cont A h u p r i
  have hK (i) : ContinuousAt (fun δ => K δ i) 0 := by
    simp_rw [K,witnessSlope_normalize]
    exact continuousAt_id.smul (hV i)
  have hX (i) : ContinuousAt (fun δ => X δ i) 0 := by
    unfold X witnessState
    exact continuousAt_const.add ((ca_finite_sum _ 0 (fun j =>
      continuousAt_const.smul (hK j))).const_smul h)
  have hX0 (i) : X 0 i=u := by simp [X,witnessState,witnessSlope]
  have hD (i) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    exact ca_finite_sum _ 0 (fun j => continuousAt_const.mul (radialAmplitude_cont A h _ j))
  have hZ (i j) : ContinuousAt (fun δ => Z δ i j) 0 := by
    unfold Z rayStageVec
    exact ((ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k))).sub
      (ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k)))).const_smul h
  have hv0 : V 0=p := funext (normalizedSlope_zero A h u p r)
  have hL_each (e : F) : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    have hc : Continuous (fun L' : ℝ => L' * ‖Z 0 e.val.1 e.val.2‖) := by fun_prop
    have hh' : ‖p e.val.1-p e.val.2‖ < Λ * ‖Z 0 e.val.1 e.val.2‖ := by
      simpa [Z,hv0] using hstrict e.val.1 e.val.2 e.property.1 e.property.2
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (Ioi_mem_nhds hh'))
  have hL_pack : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      0 < L' ∧ L'<Λ ∧ ∀ e : F, ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,
      Filter.eventually_all.mpr hL_each] with L' h0 h1 hp
    exact ⟨h0,h1,hp⟩
  obtain ⟨L',hL0,hL1,hLt⟩ := hL_pack.exists
  let L : ℝ≥0 := ⟨L',le_of_lt hL0⟩
  have hZpos (e : F) : 0 < ‖Z 0 e.val.1 e.val.2‖ := by
    by_contra! hn
    exact (not_lt_of_ge (norm_nonneg _)) ((hLt e).trans_le (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL0) hn))
  have hRe_each (e : F) : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      R' < ‖Z 0 e.val.1 e.val.2‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hZpos e))
  have hR_pack : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < R' ∧ ∀ e : F, R' < ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [self_mem_nhdsWithin,Filter.eventually_all.mpr hRe_each] with R' hp h
    exact ⟨hp,h⟩
  obtain ⟨R',hR0,hRz⟩ := hR_pack.exists
  have hZev (e : F) : ∀ᶠ δ : ℝ in nhds 0,
      R' < ‖Z δ e.val.1 e.val.2‖ ∧
      ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖ := by
    have hz := (hZ e.val.1 e.val.2).norm
    have hl := ((hV e.val.1).sub (hV e.val.2)).norm
    exact (hz.eventually (Ioi_mem_nhds (hRz e))).and
      (hl.eventually_lt ((continuousAt_const (y := (L:ℝ))).mul hz) (by simpa [hv0,L] using hLt e))
  let B₀ := 1+∑ i, ‖p i‖
  have hB0 : 0 < B₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hVev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, ‖V δ i‖ < B₀ := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (p j)) (Finset.mem_univ i)
    have h0 : ‖V 0 i‖ < B₀ := by rw [hv0]; dsimp [B₀]; linarith
    exact (hV i).norm.eventually (Iio_mem_nhds h0)
  have hXev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, dist (X δ i) u < 1/4 :=
    ((hX i).dist continuousAt_const).eventually (Iio_mem_nhds (by change dist (X 0 i) u < _; rw [hX0,dist_self]; norm_num))
  have hDev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, D δ i ≠ 0 :=
    (hD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  let ψ : ContDiffBump (0:H) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨Kψ,hKψ⟩ := RKExactExtension.compact_contDiff_lipschitz (ψ : H → ℝ) ψ.contDiff ψ.hasCompactSupport
  obtain ⟨C,hC⟩ := RKExactExtension.compact_contDiff_lipschitz (RKExactExtension.sampleProjection u)
    (RKExactExtension.sampleProjection_structure u hu).1 (RKExactExtension.sampleProjection_structure u hu).2.1
  let Q := ∑ i, -4*r i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => by linarith [hr i]
  let budget (δ : ℝ) := (L:ℝ)+(C:ℝ)*(δ*B₀) + Q*(δ^2+δ*(2*(Kψ:ℝ)/R'))
  have hbudget : Continuous budget := by dsimp [budget]; fun_prop
  have hBev : ∀ᶠ δ : ℝ in nhds 0, budget δ < Λ :=
    hbudget.continuousAt.eventually (Iio_mem_nhds (by simpa [budget,L] using hL1))
  have hRev : ∀ᶠ δ : ℝ in nhds 0, δ*R' < 1/4 :=
    (show Continuous (fun δ : ℝ => δ*R') by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by norm_num))
  have hGev := normalizedGrowth_positive A h u p r hu horth hbad
  have hall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧
      (∀ e : F, R'<‖Z δ e.val.1 e.val.2‖ ∧
        ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖) ∧
      (∀ i, ‖V δ i‖<B₀) ∧ (∀ i, dist (X δ i) u < 1/4) ∧
      (∀ i, D δ i≠0) ∧ budget δ<Λ ∧ δ*R'<1/4 ∧
      ‖u‖ < ‖u+h • ∑ i,A.b i • K δ i‖ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hZev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hVev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hXev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hDev),mem_nhdsWithin_of_mem_nhds hBev,
      mem_nhdsWithin_of_mem_nhds hRev,hGev] with δ hp hz hv hx hd hb hr hG
    exact ⟨hp,hz,hv,hx,hd,hb,hr,hG⟩
  obtain ⟨δ,hδ,hz,hv,hx,hd,hb,hrsmall,hG⟩ := hall.exists
  have hsNorm (i : Fin n) : ‖X δ i‖ ≤ 5/4 := by
    have hh' := norm_add_le (X δ i-u) u
    rw [sub_add_cancel,hu,← dist_eq_norm] at hh'
    linarith [hx i]
  have hsMin (i : Fin n) : (1:ℝ)/2 ≤ ‖X δ i‖^2 := by
    have hh' := norm_add_le (u-X δ i) (X δ i)
    rw [sub_add_cancel,hu,← dist_eq_norm,dist_comm u] at hh'
    have hh'' : (3:ℝ)/4 ≤ ‖X δ i‖ := by linarith [hx i]
    nlinarith
  have hre (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ = δ^2*r i :=
    witnessDissipation_exact A h u p r hu horth δ i (hd i)
  have hsum : (∑ i, -⟪X δ i,K δ i⟫_ℝ/‖X δ i‖^2) ≤ δ^2*Q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hre,div_le_iff₀ (by linarith [hsMin i] : 0 < ‖X δ i‖^2)]
    have hq0 : 0 ≤ δ^2*(-r i) := mul_nonneg (sq_nonneg _) (by linarith [hr i])
    nlinarith [mul_nonneg hq0 (show 0 ≤ ‖X δ i‖^2-1/2 by linarith [hsMin i])]
  have hseptime (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) : A.c i=A.c j :=
    mul_right_cancel₀ (ne_of_gt hh) (add_left_cancel he)
  have hsep (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) (hne : i≠j) :
      δ*R' ≤ dist (X δ i) (X δ j) := by
    have hs := (hz ⟨(i,j),hne,hseptime i j he⟩).1
    rw [dist_eq_norm,witnessState_normalize_diff,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hs) (le_of_lt hδ)
  have hcmp (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) :
      dist (K δ i) (K δ j) ≤ (L:ℝ)*dist (X δ i) (X δ j) := by
    by_cases hn : i=j
    · rw [hn,dist_self,dist_self,mul_zero]
    · have hs := (hz ⟨(i,j),hn,hseptime i j he⟩).2
      have hk (i : Fin n) : K δ i=δ • V δ i := witnessSlope_normalize A h u p r δ i
      have hXd : X δ i-X δ j=δ • Z δ i j := witnessState_normalize_diff A h u p r δ i j
      rw [dist_eq_norm,dist_eq_norm,hk i,hk j,← smul_sub,hXd,norm_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos hδ]
      calc
        _ ≤ δ*((L:ℝ)*‖Z δ i j‖) := mul_le_mul_of_nonneg_left hs.le hδ.le
        _ = _ := by ring
  have hqb (i : Fin n) : ‖K δ i‖ ≤ δ*B₀ := by
    change ‖witnessSlope A h u p r δ i‖ ≤ _
    rw [witnessSlope_normalize,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hv i).le hδ.le
  have hsem (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ ≤ 0 := by
    rw [hre i]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hr i)
  apply smooth_fixed_step_growth_from_finite_samples μ A t h u (X δ) (K δ) hu C hC L (δ*B₀)
    (δ*R') 2 Λ (by positivity) (by positivity) (by norm_num)
    (fun i => (hx i).le) (fun i => by linarith [hsNorm i]) hsep hqb hsem
    hcmp ψ rfl Kψ hKψ _ (fun _ => rfl) hG
  have hu' : (∑ i, -⟪X δ i,K δ i⟫_ℝ/‖X δ i‖^2)*(1+2*(Kψ:ℝ)/(δ*R')) ≤
      (δ^2*Q)*(1+2*(Kψ:ℝ)/(δ*R')) := mul_le_mul_of_nonneg_right hsum (by positivity)
  have he : δ^2*Q*(1+2*(Kψ:ℝ)/(δ*R')) = Q*(δ^2+δ*(2*(Kψ:ℝ)/R')) := by
    field_simp [ne_of_gt hδ,ne_of_gt hR0] <;> ring
  rw [he] at hu'
  exact le_trans (add_le_add_left hu' _) hb.le
#print axioms strict_gram_vectors_grow_actual_step
end
end RKUniform
open scoped NNReal Topology
open Filter Set Metric
namespace RKExactExtension
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

theorem finite_strict_margin {I : Type*} [Fintype I] (x y : I → H) (Λ : ℝ) (hΛ : 0 < Λ)
    (h : ∀ i j, i ≠ j → dist (y i) (y j) < Λ*dist (x i) (x j)) :
    ∃ L : ℝ≥0, (L:ℝ) < Λ ∧ ∀ i j, dist (y i) (y j) ≤ (L:ℝ)*dist (x i) (x j) := by
  classical
  have he (i j : I) : ∀ᶠ b : ℝ in nhdsWithin Λ (Set.Iio Λ),
      dist (y i) (y j) ≤ b*dist (x i) (x j) := by
    by_cases e : i=j
    · subst j
      exact Eventually.of_forall (fun b => by simp)
    · have hp : Continuous (fun b : ℝ => b*dist (x i) (x j)) := by fun_prop
      have hh : ∀ᶠ b : ℝ in nhds Λ, dist (y i) (y j) < b*dist (x i) (x j) :=
        hp.continuousAt.eventually (Ioi_mem_nhds (h i j e))
      exact mem_nhdsWithin_of_mem_nhds (hh.mono (fun b hb => le_of_lt hb))
  have hall : ∀ᶠ b : ℝ in nhdsWithin Λ (Set.Iio Λ), ∀ i j,
    dist (y i) (y j) ≤ b*dist (x i) (x j) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (he i))
  have pack : ∀ᶠ b : ℝ in nhdsWithin Λ (Set.Iio Λ), 0 < b ∧ b < Λ ∧
    ∀ i j, dist (y i) (y j) ≤ b*dist (x i) (x j) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,hall] with b hb hl hbc
    exact ⟨hb,hl,hbc⟩
  obtain ⟨b,hb,hbl,h⟩ := pack.exists
  exact ⟨⟨b,le_of_lt hb⟩,hbl,h⟩

theorem next_strict_sample_outside_span {I : Type*} [Fintype I]
    (x y : I → H) (z : H) (S : Submodule ℝ H) (hS : S ≠ ⊤)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hpair : ∀ i j, i ≠ j → dist (y i) (y j) < Λ*dist (x i) (x j))
    (hnew : ∀ i, z ≠ x i) :
    ∃ q : H, q∉S ∧ ∀ i, dist q (y i) < Λ*dist z (x i) := by
  classical
  have hx : Function.Injective x := by
    intro i j he
    by_contra hn
    have hh := hpair i j hn
    rw [he,dist_self,mul_zero] at hh
    exact (not_lt_of_ge dist_nonneg) hh
  obtain ⟨L,hL,hp⟩ := finite_strict_margin x y Λ hΛ hpair
  let K := Set.range x
  let f (t : H) := if h : t∈K then y (Classical.choose h) else 0
  have hf (i : I) : f (x i) = y i := by
    have hi : x i ∈ K := mem_range_self _
    change (if h : x i ∈ K then y (Classical.choose h) else 0) = y i
    rw [dif_pos hi]
    congr 1
    exact hx (Classical.choose_spec hi)
  have hl : LipschitzOnWith L f K := LipschitzOnWith.of_dist_le_mul (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simpa only [hf] using hp i j)
  obtain ⟨g,hg,hge⟩ := kirszbraun_on_hilbert_proper K f L hl
  have hgi (i : I) : g (x i) = y i := (hge (mem_range_self i)).trans (hf i)
  have hm (i : I) : dist (g z) (y i) < Λ*dist z (x i) := by
    rw [← hgi i]
    exact (hg.dist_le_mul _ _).trans_lt (mul_lt_mul_of_pos_right hL (dist_pos.mpr (hnew i)))
  by_cases hz : g z ∈ S
  · obtain ⟨w,hw⟩ : ∃ w : H, w∉S := by
      by_contra! hn
      exact hS (top_le_iff.mp (fun w _ => hn w))
    let a (d : ℝ) := g z+d • w
    have ha : Continuous a := by dsimp [a]; fun_prop
    have hip (i : I) : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0),
        dist (a d) (y i) < Λ*dist z (x i) := by
      have hc : Continuous (fun d : ℝ => dist (a d) (y i)) := ha.dist continuous_const
      exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (Iio_mem_nhds (by simpa [a] using hm i)))
    have hia : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i,
      dist (a d) (y i) < Λ*dist z (x i) := Filter.eventually_all.mpr hip
    have ha' : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < d ∧
      ∀ i, dist (a d) (y i) < Λ*dist z (x i) := by
      filter_upwards [self_mem_nhdsWithin,hia] with d hd h
      exact ⟨hd,h⟩
    obtain ⟨d,hd,hda⟩ := ha'.exists
    refine ⟨a d,fun H => hw ?_,hda⟩
    have hdiff := S.sub_mem H hz
    have he : d • w ∈ S := by simpa [a] using hdiff
    have he' := S.smul_mem d⁻¹ he
    simpa [smul_smul,inv_mul_cancel₀ (ne_of_gt hd)] using he'
  · exact ⟨g z,hz,hm⟩
#print axioms next_strict_sample_outside_span
end
end RKExactExtension
open scoped BigOperators InnerProductSpace NNReal
open Set Metric
namespace RKUniform
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
 [FiniteDimensional ℝ H]
noncomputable section

def ReducedKeys (A : Tableau n) : Prop :=
  ∀ i j, i ≠ j → A.c i = A.c j → A.a i ≠ A.a j

theorem strict_stage_witness_existing
    (A : Tableau n) (hred : ReducedKeys A) (ρ : ℝ) (hρ : 0 < ρ)
    (hdim : n ≤ Module.finrank ℝ H) :
    ∃ p : Fin n → H, LinearIndependent ℝ p ∧
      ∀ i j, i ≠ j → A.c i=A.c j →
        dist (p i) (p j) <
          ρ*dist (∑ k,A.a i k • p k) (∑ k,A.a j k • p k) := by
  classical
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ p : Fin k → H, LinearIndependent ℝ p ∧
        ∀ i j, i≠j → A.c (Fin.castLE hk i)=A.c (Fin.castLE hk j) →
          dist (p i) (p j) <
            ρ*dist (∑ l, A.a (Fin.castLE hk i) (Fin.castLE hk l) • p l)
              (∑ l,A.a (Fin.castLE hk j) (Fin.castLE hk l) • p l) := by
    induction k with
    | zero => exact ⟨fun i => Fin.elim0 i, linearIndependent_empty_type,fun i => Fin.elim0 i⟩
    | succ k ih =>
      have hkn : k ≤ n := by omega
      obtain ⟨p,hp,hold⟩ := ih hkn
      let I (j : Fin k) := Fin.castLE hkn j
      let N := Fin.castLE hk (Fin.last k)
      let J := {j : Fin k // A.c (I j)=A.c N}
      let z (i : Fin n) := ∑ l,A.a i (I l) • p l
      have Hnew (j : J) : z N ≠ z (I j) := by
        intro he
        have hsum : (∑ l,A.a N (I l) • p l) = ∑ l,A.a (I j) (I l) • p l := he
        have heach := (Fintype.linearIndependent_iffₛ.mp hp) _ _ hsum
        have hne : N ≠ I j := by
          intro hh
          have hv := congrArg Fin.val hh
          change k = j.val.val at hv
          omega
        apply hred N (I j) hne j.property.symm
        funext l
        by_cases hl : l.val < k
        · exact heach ⟨l.val,hl⟩
        · have hk' : k ≤ l.val := by omega
          rw [A.explicit N l hk', A.explicit (I j) l (by change j.val.val ≤ l.val; omega)]
      let S := Submodule.span ℝ (Set.range p)
      have hS : S ≠ ⊤ := by
        intro h
        have hf : Module.finrank ℝ S = k := by
          simpa [S] using finrank_span_eq_card hp
        rw [h,finrank_top] at hf
        omega
      obtain ⟨q,hq,hnq⟩ := RKExactExtension.next_strict_sample_outside_span
        (fun j : J => z (I j)) (fun j : J => p j) (z N) S hS ρ hρ
        (fun i j hij => hold i j (fun e => hij (Subtype.ext e)) (i.property.trans j.property.symm)) Hnew
      let p' : Fin (k+1) → H := Fin.snoc p q
      refine ⟨p',linearIndependent_fin_snoc.mpr ⟨hp,hq⟩,?_⟩
      have hstate (i : Fin (k+1)) :
          (∑ l, A.a (Fin.castLE hk i) (Fin.castLE hk l) • p' l) = z (Fin.castLE hk i) := by
        rw [Fin.sum_univ_castSucc]
        have hzero : A.a (Fin.castLE hk i) N = 0 :=
          A.explicit _ _ (by change i.val≤k; omega)
        simp [N] at hzero
        change (∑ l : Fin k, A.a (Fin.castLE hk i) (I l) • p' l.castSucc) +
          A.a (Fin.castLE hk i) N • p' (Fin.last k) = _
        rw [hzero,zero_smul,add_zero]
        simp [p',z]
      intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> intro hij ht
      · exact (hij rfl).elim
      · rename_i j
        rw [hstate,hstate]
        change A.c N=A.c (I j) at ht
        have h := hnq ⟨j,ht.symm⟩
        simpa [p',N,I] using h
      · rename_i i
        rw [hstate,hstate]
        change A.c (I i)=A.c N at ht
        have h := hnq ⟨i,ht⟩
        simpa [p',N,I,dist_comm] using h
      · rename_i i j
        rw [hstate,hstate]
        change A.c (I i)=A.c (I j) at ht
        have hh : i≠j := fun he' => hij (congrArg Fin.castSucc he')
        simpa [p',z,I] using hold i j hh ht
  obtain ⟨p,hp,hq⟩ := aux n (le_refl n)
  refine ⟨p,hp,?_⟩
  simpa using hq
#print axioms strict_stage_witness_existing
end
end RKUniform