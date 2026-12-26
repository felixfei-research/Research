import KleinGordonWeightedNonlinearBound

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2000000

/-- A global actual ray field is confined to a weighted exponential
envelope by a first-crossing argument. All Taylor coefficients, not a
finite truncation, enter the nonlinear estimate. Constants are uniform
if the actual seed and inverse loss are uniform. -/
theorem actual_ray_growth_bootstrap (d : ℕ→ℂ) (A : ℝ) (hA : 1≤A)
    (hcoef : ∀ n,‖d n‖≤A^(n+1)) (f : ℝ→Wiener) (hfc : Causal f)
    (hcont : ContinuousOn f (Ici 0))
    (hsum : ∀ t,0≤t→Summable (fun n=>‖d n • rayFold f (n+3) t‖))
    (a M S : ℝ) (ha : 0<a) (hM : 0≤M) (hS : 0≤S)
    (hseed : ∀ t∈Icc 0 a,‖f t‖≤S)
    (hinv : ∀ t,a≤t→‖f t‖≤M*‖rayNonlinear d f t‖) :
    let B := 8*(S+1)
    let ν := 16*(M+1)*A*B
    ∀ t,0≤t→‖f t‖≤B*rayGrowthWeight ν t := by
  let B := 8*(S+1)
  let ν := 16*(M+1)*A*B
  have hB : 0<B := by unfold B;positivity
  have hν : 0<ν := by unfold ν;positivity
  let k := A*B*(4/ν)
  have hk : 0≤k := by unfold k;positivity
  have hkEq : k=1/(4*(M+1)) := by
    unfold k ν
    field_simp [show M+1≠0 by positivity,show A≠0 by linarith,hB.ne']
    norm_num
  have hk4 : k≤1/4 := by
    rw [hkEq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hkhalf : k≤1/2 := by linarith
  have hMk : M*k≤1/4 := by
    rw [hkEq]
    have hpos : 0<4*(M+1) := by positivity
    rw [mul_one_div]
    exact (div_le_iff₀ hpos).2 (by linarith)
  have hcoeff : 2*M*k^2≤1/2 := by
    have h := mul_le_mul hMk hk4 hk (by norm_num : (0:ℝ)≤1/4)
    nlinarith
  have hseed' : ∀ t∈Icc 0 a,‖f t‖<B*rayGrowthWeight ν t := by
    intro t ht
    have hh := mul_le_mul_of_nonneg_left (rayGrowthWeight_lower ν t hν.le ht.1) hB.le
    unfold B at hh
    linarith [hseed t ht]
  let z : ℝ→ℝ := fun t=>‖f (max 0 t)‖/rayGrowthWeight ν (max 0 t)
  have hz0 : ∀ t : ℝ,0≤t→z t=‖f t‖/rayGrowthWeight ν t := by
    intro t ht;unfold z;rw [max_eq_right ht]
  have hm : Continuous (fun t:ℝ=>max 0 t) := continuous_const.max continuous_id
  have hweight : ContinuousOn (rayGrowthWeight ν) (Ici 0) := by
    unfold rayGrowthWeight
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
      (fun t ht=>pow_ne_zero _ (by linarith [mul_nonneg hν.le ht]))
  have hzc : Continuous z := by
    unfold z
    exact (hcont.comp_continuous hm (fun t=>show (0:ℝ)≤max 0 t from le_max_left _ _)).norm.div
      (hweight.comp_continuous hm (fun t=>show (0:ℝ)≤max 0 t from le_max_left _ _))
      (fun t=>(rayGrowthWeight_positive ν _ hν.le (le_max_left _ _)).ne')
  have hseedz : ∀ t∈Icc 0 a,z t<B := by
    intro t ht
    rw [hz0 t ht.1]
    exact (div_lt_iff₀ (rayGrowthWeight_positive ν t hν.le ht.1)).2 (hseed' t ht)
  change ∀ t:ℝ,0≤t→‖f t‖≤B*rayGrowthWeight ν t
  intro t ht
  by_contra! hbad
  have hbadz : B≤z t := by
    rw [hz0 t ht]
    exact (le_div_iff₀ (rayGrowthWeight_positive ν t hν.le ht)).2 hbad.le
  let E : Set ℝ := Icc 0 t ∩ z ⁻¹' Ici B
  have hE : IsCompact E := isCompact_Icc.inter_right (isClosed_Ici.preimage hzc)
  have hEt : t∈E := ⟨⟨ht,le_rfl⟩,hbadz⟩
  obtain ⟨u,hu,hmin⟩ := hE.exists_isMinOn ⟨t,hEt⟩ continuous_id.continuousOn
  have hu0 : 0≤u := hu.1.1
  have hut : u≤t := hu.1.2
  have huz : B≤z u := hu.2
  have h0 : z 0<B := hseedz 0 ⟨le_rfl,ha.le⟩
  have huEq : z u=B := by
    have hh := intermediate_value_Icc hu0 hzc.continuousOn
    obtain ⟨v,hv,hvEq⟩ := hh (show B∈Icc (z 0) (z u) from ⟨h0.le,huz⟩)
    have hvE : v∈E := ⟨⟨hv.1,hv.2.trans hut⟩,by change B≤z v;rw [hvEq]⟩
    have h := hmin hvE
    have hvu : v=u := le_antisymm hv.2 h
    simpa [hvu] using hvEq
  have hau : a<u := by
    by_contra! h
    have hh := hseedz u ⟨hu0,h⟩
    linarith
  have hbu : ∀ s∈Icc 0 u,‖f s‖≤B*rayGrowthWeight ν s := by
    intro s hs
    have hzs : z s≤B := by
      by_cases he : s=u
      · rw [he,huEq]
      · by_contra! h
        have hEs : s∈E := ⟨⟨hs.1,hs.2.trans hut⟩,h.le⟩
        exact he (le_antisymm hs.2 (hmin hEs))
    rw [hz0 s hs.1] at hzs
    exact (div_le_iff₀ (rayGrowthWeight_positive ν s hν.le hs.1)).1 hzs
  have huweight := rayGrowthWeight_positive ν u hν.le hu0
  have hue : ‖f u‖=B*rayGrowthWeight ν u := (div_eq_iff huweight.ne').1 (by simpa only [hz0 u hu0] using huEq)
  have hnon := rayNonlinear_weighted_bound d A hA hcoef f hfc hcont ν B u hν hB.le hbu hkhalf u ⟨hu0,le_rfl⟩ (hsum u hu0)
  have hfinal := (hinv u hau.le).trans (mul_le_mul_of_nonneg_left hnon hM)
  change ‖f u‖≤M*(2*B*k^2*rayGrowthWeight ν u) at hfinal
  have hfinal' : ‖f u‖≤(B*rayGrowthWeight ν u)/2 := by
    calc
      _ ≤ (2*M*k^2)*(B*rayGrowthWeight ν u) := hfinal.trans_eq (by ring)
      _ ≤ (1/2)*(B*rayGrowthWeight ν u) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by ring
  rw [hue] at hfinal'
  linarith [mul_pos hB huweight]

end KGActual
#print axioms KGActual.actual_ray_growth_bootstrap
