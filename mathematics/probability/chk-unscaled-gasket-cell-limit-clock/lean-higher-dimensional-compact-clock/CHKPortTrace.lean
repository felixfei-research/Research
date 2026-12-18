import CHKDiscreteGreen
open Finset Set Filter Topology
namespace CHKClock
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem port_charge_error (w : V→V→ℝ) (hs : ∀ i j,w i j=w j i)
    (hw : ∀ i j,0≤w i j) (u H : V→ℝ) (o : V) (ports shell : Set V)
    (ho : o∈ports) (huo : u o=1) (hagree : ∀ i∈ports,u i=H i)
    (hground : ∀ i∈shell,u i=0)
    (hu0 : ∀ i,0≤u i) (hfree : ∀ i≠o, i∉shell → charge w u i=0)
    (hHar : ∀ i∉ports,charge w H i=0)
    {K m ε : ℝ} (hK : greenEnergy w H H=K)
    (hε : ∀ i∈shell,|H i-m|≤ε) :
    0≤greenEnergy w u u ∧
      |K-greenEnergy w u u*(1-m)|≤ε*greenEnergy w u u := by
  let J := (univ : Finset V).erase o
  have hsum (f : V→ℝ) : ∑ i,f i = f o + ∑ i∈J,f i := by
    unfold J
    simpa only [add_comm] using (Finset.sum_erase_add (s:=(univ : Finset V)) f (mem_univ o)).symm
  have hpos (i) (hi : i∈J) : charge w u i≤0 := by
    have hio : i≠o := (mem_erase.mp hi).1
    by_cases h : i∈shell
    · unfold charge
      apply sum_nonpos
      intro j _
      simp only [hground i h,zero_sub,mul_neg]
      exact neg_nonpos.mpr (mul_nonneg (hw i j) (hu0 j))
    · rw [hfree i hio h]
  have hsum0 := charge_sum_zero w hs u
  rw [hsum] at hsum0
  have hq : greenEnergy w u u=charge w u o := by
    rw [green_eq_charge w hs,hsum,huo,one_mul]
    have hz : (∑ i∈J,u i*charge w u i)=0 := sum_eq_zero (fun i hi=>by
      by_cases h : i∈shell
      · simp [hground i h]
      · simp [hfree i (mem_erase.mp hi).1 h])
    rw [hz,add_zero]
  have hMq : (∑ i∈J,-charge w u i)=greenEnergy w u u := by
    rw [sum_neg_distrib,hq]
    linarith
  have hQ0 : 0≤greenEnergy w u u := by
    rw [←hMq]
    exact sum_nonneg (fun i hi=>neg_nonneg.mpr (hpos i hi))
  refine ⟨hQ0,?_⟩
  have hpair := trace_pairing w hs hHar hagree
  rw [hK,green_eq_charge w hs,hsum,←hagree o ho,huo,one_mul,←hq] at hpair
  have hDiff : K-greenEnergy w u u*(1-m)=∑ i∈J,(H i-m)*charge w u i := by
    have Hsum : ∑ i∈J,charge w u i = -greenEnergy w u u := by rw [hq]; linarith
    simp_rw [sub_mul,sum_sub_distrib,←mul_sum,Hsum]
    linarith
  rw [hDiff,←hMq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : i∈shell
  · rw [abs_mul,abs_of_nonpos (hpos i hi)]
    exact mul_le_mul_of_nonneg_right (hε i h) (neg_nonneg.mpr (hpos i hi))
  · simp [hfree i (mem_erase.mp hi).1 h]

theorem all_port_limit {d : ℕ} (hd : 0<d) {q e : ℕ→ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ l in atTop,0≤q l ∧
      |2*(d:ℝ)/((d:ℝ)+1)-q l*(1-1/((d:ℝ)+1))|≤e l*q l) :
    Tendsto q atTop (𝓝 2) := by
  let c := 1-1/((d:ℝ)+1)
  have hdp : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  have hc : 0<c := by dsimp [c]; rw [sub_pos,div_lt_one (by positivity)]; linarith
  have hK : 2*(d:ℝ)/((d:ℝ)+1)=2*c := by dsimp [c]; field_simp; ring
  have hEc : ∀ᶠ l in atTop,e l<c/2 := he.eventually_lt_const (by positivity)
  have hDiff : ∀ᶠ l in atTop, |q l-2| ≤ (4/c)*e l := by
    filter_upwards [h,hEc] with l hl hEl
    have hh : |2*c-q l*c|≤e l*q l := hK ▸ hl.2
    have hQ : q l≤4 := by
      have h := (neg_le_abs (2*c-q l*c)).trans hh
      nlinarith [mul_le_mul_of_nonneg_right hEl.le hl.1]
    have hN : 0≤e l*q l := (abs_nonneg _).trans hh
    have hscale : c * |q l-2| = |2*c-q l*c| := by
      calc
        c*|q l-2| = |c*(q l-2)| := by rw [abs_mul,abs_of_nonneg hc.le]
        _ = |-(c*(q l-2))| := (abs_neg _).symm
        _ = |2*c-q l*c| := by congr 1; ring
    have hR : c*|q l-2|≤4*e l := by
      rw [hscale]
      by_cases hE : 0≤e l
      · exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hQ hE])
      · have hzero : q l=0 := by nlinarith [mul_nonneg (neg_nonneg.mpr (not_le.mp hE).le) hl.1]
        simp only [hzero,mul_zero,zero_mul,sub_zero,abs_of_nonneg (by positivity : 0≤2*c)] at hh
        linarith
    calc
      |q l-2| ≤ (4*e l)/c := (le_div_iff₀ hc).2 (by nlinarith)
      _ = (4/c)*e l := by ring
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun l => (4/c)*e l) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul he
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) ?_ ht
  filter_upwards [hDiff] with l hl
  simpa only [Real.dist_eq] using hl

end CHKClock
