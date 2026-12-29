import ASEPActualPalmScaledGridComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmScaledModulusTight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→NNReal→Ω→ℝ) (T:ℕ→NNReal):Prop:=
  ∀ε:ℝ,0<ε→∀ζ:ENNReal,0<ζ→∃m₀:ℕ,0<m₀∧∀m≥m₀,∀ᶠn:ℕ in atTop,
    μ (actualPalmScaledGridModulusEvent (X n) (T n) m ε)≤ζ

theorem actualPalmScaledModulusTightFromBound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→NNReal→Ω→ℝ) (T:ℕ→NNReal)
    (ht:Tendsto (fun n=>(T n:ℝ)) atTop atTop)
    (H:∀δ:ℝ,0<δ→∃C:ℝ,0≤C∧∀ᶠn:ℕ in atTop,∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      μ (actualPalmScaledGridModulusEvent (X n) (T n) m ε)≤
        ENNReal.ofReal (C*(1/(m:ℝ)+1/(T n:ℝ))/(ε/2)^4)+ENNReal.ofReal (δ/(ε/4)^2)):
    actualPalmScaledModulusTight μ X T:=by
  intro ε hε ζ hζ
  by_cases htop:ζ=⊤
  · exact ⟨1,by decide,fun m hm=>Eventually.of_forall fun _=>htop ▸ le_top⟩
  have hz:0<ζ.toReal:=ENNReal.toReal_pos hζ.ne' htop
  let d:=ζ.toReal*(ε/4)^2/4
  have hd:0<d:=by unfold d;positivity
  obtain ⟨C,hC,HC⟩:=H d hd
  let A:=4*C/(ζ.toReal*(ε/2)^4)
  have hA:0≤A:=by unfold A;positivity
  obtain ⟨a,ha⟩:=exists_nat_ge A
  refine ⟨a+1,by omega,?_⟩
  intro m hm
  have hm':0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hmA:A≤(m:ℝ):=ha.trans (by exact_mod_cast (show a≤m by omega))
  have hT:∀ᶠn:ℕ in atTop,max 1 A≤(T n:ℝ):=tendsto_atTop.mp ht _
  filter_upwards [HC,hT] with n hCn hTn
  have ht':0<(T n:ℝ):=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hTn)
  have htA:A≤(T n:ℝ):=(le_max_right _ _).trans hTn
  have hmB:4*C≤(m:ℝ)*(ζ.toReal*(ε/2)^4):=(div_le_iff₀ (by positivity)).mp hmA
  have htB:4*C≤(T n:ℝ)*(ζ.toReal*(ε/2)^4):=(div_le_iff₀ (by positivity)).mp htA
  have hmE:C/(m:ℝ)≤ζ.toReal*(ε/2)^4/4:=by
    apply (div_le_iff₀ hm').mpr
    linarith only [hmB]
  have htE:C/(T n:ℝ)≤ζ.toReal*(ε/2)^4/4:=by
    apply (div_le_iff₀ ht').mpr
    linarith only [htB]
  have h1:C*(1/(m:ℝ)+1/(T n:ℝ))/(ε/2)^4≤ζ.toReal/2:=by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_add,mul_one_div,mul_one_div]
    linarith only [hmE,htE]
  have h2:d/(ε/4)^2≤ζ.toReal/2:=by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold d
    nlinarith [mul_nonneg hz.le (sq_nonneg (ε/4))]
  apply (hCn m (by omega) ε hε).trans
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h1,h2])

theorem actualPalmScaledModulusTightAdd {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y:ℕ→NNReal→Ω→ℝ) (T:ℕ→NNReal)
    (hX:actualPalmScaledModulusTight μ X T) (hY:actualPalmScaledModulusTight μ Y T):
    actualPalmScaledModulusTight μ (fun n t a=>X n t a+Y n t a) T:=by
  intro ε hε ζ hζ
  by_cases htop:ζ=⊤
  · exact ⟨1,by decide,fun m hm=>Eventually.of_forall fun _=>htop ▸ le_top⟩
  have hζ':0<ζ/2:=ENNReal.div_pos hζ.ne' (by norm_num)
  obtain ⟨a,ha,hA⟩:=hX (ε/2) (by positivity) (ζ/2) hζ'
  obtain ⟨b,hb,hB⟩:=hY (ε/2) (by positivity) (ζ/2) hζ'
  refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
  intro m hm
  filter_upwards [hA m ((le_max_left _ _).trans hm),hB m ((le_max_right _ _).trans hm)] with n h1 h2
  let A:=actualPalmScaledGridModulusEvent (X n) (T n) m (ε/2)
  let B:=actualPalmScaledGridModulusEvent (Y n) (T n) m (ε/2)
  apply le_trans (b:=μ (A∪B)) _ (measure_union_le _ _ |>.trans ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ζ)))
  apply measure_mono
  intro a ha
  obtain ⟨j,t,ht,hbad⟩:=ha
  let r:NNReal:=(j.val:NNReal)*(T n/(m:NNReal))
  by_contra hn
  have h1':|X n (r+t) a-X n r a|≤ε/2*Real.sqrt (T n:ℝ):=le_of_not_gt (fun h=>hn (Or.inl ⟨j,t,ht,h⟩))
  have h2':|Y n (r+t) a-Y n r a|≤ε/2*Real.sqrt (T n:ℝ):=le_of_not_gt (fun h=>hn (Or.inr ⟨j,t,ht,h⟩))
  change ε*Real.sqrt (T n:ℝ)< |X n (r+t) a+Y n (r+t) a-(X n r a+Y n r a)| at hbad
  rw [show X n (r+t) a+Y n (r+t) a-(X n r a+Y n r a)=
    (X n (r+t) a-X n r a)+(Y n (r+t) a-Y n r a) by ring] at hbad
  linarith [abs_add_le (X n (r+t) a-X n r a) (Y n (r+t) a-Y n r a)]

#print axioms actualPalmScaledModulusTight
#print axioms actualPalmScaledModulusTightFromBound
#print axioms actualPalmScaledModulusTightAdd
end
end ASEPTwoPin
