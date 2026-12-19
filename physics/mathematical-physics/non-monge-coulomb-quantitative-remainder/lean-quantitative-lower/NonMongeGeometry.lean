import NonMongeGeometryJets

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NonMongeCoulomb

def slack (u : X→ℝ) (q : Config) : ℝ := (coulomb q).toReal - dual u q

/-- Geometry of the actual four outer-chart pieces and their disjoint
permutation tubes. Analytic coefficients below are local Taylor and
divergence jet estimates, before any energy or variational statement. -/
structure NormalTubeData (u f : X→ℝ) (dom : Config→Prop) where
  tube : Set Config
  inner : Set Config
  inner_sub : inner ⊆ tube
  radius : Config→ℝ
  normalHessian : Config→Cartesian→Cartesian→ℝ
  root : Config→Cartesian→Cartesian→ℝ
  symmetricRoot : ∀ q i j, root q i j=root q j i
  positiveRoot : ∀ q (v : Cartesian→ℝ), 0≤∑ i, ∑ j, v i*root q i j*v j
  rootSquare : ∀ q i j, (∑ k, root q i k*root q k j)=normalHessian q i j
  normal : Config→Cartesian→ℝ
  projection : Config→Cartesian→Cartesian→ℝ
  dn : Config→Cartesian→Cartesian→ℝ
  dRoot : Config→Cartesian→Cartesian→ℝ
  dr : Config→Cartesian→ℝ
  cutoff : Config→ℝ
  A : ℝ
  c : ℝ
  K : ℝ
  v₀ : ℝ
  B : ℝ
  E : ℝ
  J : ℝ
  Jpos : 0≤J
  Bbig : 81*(J+J^2)≤B
  Apos : 0≤A
  cpos : 0<c
  Kpos : 0≤K
  vpos : 0<v₀
  Bpos : 0≤B
  Epos : 0≤E
  cubic : K≤A*c
  radius_nonneg : ∀ q, 0≤radius q
  cutoff01 : ∀ q, 0≤cutoff q ∧ cutoff q≤1
  cutoff_off : ∀ q∉tube, cutoff q=0
  cutoff_in : ∀ q∈inner, cutoff q=1
  radius_small : ∀ q∈tube, A*radius q≤1
  root_floor : ∀ q∈tube, c*(radius q)^2 ≤ ∑ i, (∑ j, root q i j * normal q j)^2
  slack_Taylor : ∀ q∈tube, dom q → coulomb q≠⊤ →
    (∑ i, (∑ j, root q i j * normal q j)^2)-K*(radius q)^3 ≤ 2*slack u q
  inner_cubic_small : ∀ q∈inner, K*radius q≤c/2
  outsideFloor : ∀ q∉inner, dom q → coulomb q≠⊤ → v₀≤slack u q
  rootBound : ∀ q∈inner, ∀ i j, |root q i j|≤J
  dRootBound : ∀ q∈inner, ∀ i j, |dRoot q i j|≤J
  nBound : ∀ q∈inner, ∀ j, |normal q j|≤radius q
  projectionError : ∀ q∈inner, ∀ i j, |dn q i j-projection q i j|≤J*radius q
  projectionId : ∀ q∈inner, ∀ i, ∑ j, root q i j*projection q i j=root q i i
  drBound : ∀ q∈inner, ∀ i, |dr q i|≤J
  divW : Config→ℝ
  divProduct : ∀ q∈inner, divW q=(1-A*radius q)*
    (∑ i, ∑ j, (dRoot q i j*normal q j+root q i j*dn q i j))-
    A*(∑ i, dr q i*(∑ j, root q i j*normal q j))
  footTraceBound : ∀ q∈inner, |∑ i, root q i i| ≤ B
  observableError : ∀ q∈inner, |dual f q-(∑ i,root q i i)/2|≤B*radius q
  exteriorObservable : ∀ q∉inner, |dual f q|+|divW q|/2≤E

def NormalTubeData.rootN {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom)
    (i : Cartesian) (q : Config) := ∑ j, T.root q i j*T.normal q j

def NormalTubeData.divRoot {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom)
    (q : Config) := ∑ i, ∑ j, (T.dRoot q i j*T.normal q j+T.root q i j*T.dn q i j)

def NormalTubeData.dRadiusDotRoot {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom)
    (q : Config) := ∑ i, T.dr q i*T.rootN i q

def NormalTubeData.footTrace {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom)
    (q : Config) := ∑ i, T.root q i i

lemma NormalTubeData.rootTraceError {u f : X→ℝ} {dom : Config→Prop}
    (T : NormalTubeData u f dom) (q : Config) (hq : q∈T.inner) :
    |T.divRoot q-T.footTrace q|≤T.B*T.radius q := by
  have h := normal_root_divergence_from_raw_jets (T.root q) (T.projection q) (T.dn q) (T.dRoot q)
    (T.normal q) (T.radius q) T.J T.Jpos
    (T.rootBound q hq) (T.dRootBound q hq) (T.nBound q hq) (T.projectionError q hq)
    (T.projectionId q hq)
  exact h.trans (mul_le_mul_of_nonneg_right T.Bbig (T.radius_nonneg q))

lemma NormalTubeData.rootCrossError {u f : X→ℝ} {dom : Config→Prop}
    (T : NormalTubeData u f dom) (q : Config) (hq : q∈T.inner) :
    |T.dRadiusDotRoot q|≤T.B*T.radius q := by
  have h := normal_radius_cross_from_raw_jets (T.root q) (T.normal q) (T.dr q)
    (T.radius q) T.J T.Jpos (T.rootBound q hq) (T.nBound q hq) (T.drBound q hq)
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith [T.Bbig,T.Jpos]) (T.radius_nonneg q))

def NormalTubeData.field {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom) (i : Cartesian) (q : Config) :=
  T.cutoff q * (1-T.A*T.radius q)*T.rootN i q

theorem actual_tubular_vector_floor {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom)
    (q : Config) (hD : dom q) (hV : 0≤slack u q) (hC : coulomb q≠⊤) :
    fieldNormSq T.field q ≤ 2*slack u q := by
  by_cases hq : q∈T.tube
  · have HH := corrected_normal_floor (T.radius_nonneg q) T.Apos T.cpos T.Kpos
      (T.radius_small q hq) (T.root_floor q hq) (T.slack_Taylor q hq hD hC) T.cubic
    have hk : (T.cutoff q)^2≤1 := pow_le_one₀ (T.cutoff01 q).1 (T.cutoff01 q).2
    have hnon : 0≤(1-T.A*T.radius q)^2*(∑ i,(T.rootN i q)^2) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      _=(T.cutoff q)^2*((1-T.A*T.radius q)^2*(∑ i,(T.rootN i q)^2)) := by
        simp only [fieldNormSq,NormalTubeData.field,mul_pow,←Finset.mul_sum]
        ring
      _≤ 1*((1-T.A*T.radius q)^2*(∑ i,(T.rootN i q)^2)) :=
        mul_le_mul_of_nonneg_right hk hnon
      _≤_ := by simpa using HH
  · simp [fieldNormSq,NormalTubeData.field,T.cutoff_off q hq,hV]

lemma NormalTubeData.inner_floor {u f : X→ℝ} {dom : Config→Prop}
    (T : NormalTubeData u f dom) (q : Config) (hq : q∈T.inner)
    (hd : dom q) (hc : coulomb q≠⊤) : (T.c/4)*T.radius q^2≤slack u q := by
  have h1 := T.root_floor q (T.inner_sub hq)
  have h2 := T.slack_Taylor q (T.inner_sub hq) hd hc
  have h3 := mul_le_mul_of_nonneg_right (T.inner_cubic_small q hq) (sq_nonneg (T.radius q))
  nlinarith only [h1,h2,h3]

/-- Inside the inner tube the correction in the square-completion field
is only linear in normal distance after differentiating. -/
theorem actual_inner_divergence_deficit {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom)
    (q : Config) (hq : q∈T.inner) :
    dual f q - T.divW q/2 ≤ (2+T.A)*T.B*T.radius q := by
  have hr := T.radius_nonneg q
  have hα : 0≤1-T.A*T.radius q := by linarith [T.radius_small q (T.inner_sub hq)]
  have hα' : 1-T.A*T.radius q≤1 := by nlinarith [T.Apos]
  have h1 := (abs_le.mp (T.rootTraceError q hq)).1
  have h2 := (abs_le.mp (T.rootCrossError q hq)).2
  have h3 : T.footTrace q ≤ T.B := (abs_le.mp (T.footTraceBound q hq)).2
  have h4 : dual f q-T.footTrace q/2 ≤ T.B*T.radius q := (abs_le.mp (T.observableError q hq)).2
  have h5 := mul_le_mul_of_nonneg_left h1 hα
  have h6 := mul_le_mul_of_nonneg_left h2 T.Apos
  have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg T.Apos hr)
  have h8 := mul_le_mul_of_nonneg_right hα' (mul_nonneg T.Bpos hr)
  have h9 : -(T.B*T.radius q) ≤ (1-T.A*T.radius q)*(T.divRoot q-T.footTrace q) := by
    nlinarith only [h5,h8]
  have ha : T.footTrace q-(1-T.A*T.radius q)*T.divRoot q ≤
      T.B*T.radius q+T.A*T.radius q*T.B := by
    calc
      _ = -((1-T.A*T.radius q)*(T.divRoot q-T.footTrace q))+
           T.A*T.radius q*T.footTrace q := by ring
      _ ≤ _ := add_le_add (by linarith only [h9]) h7
  rw [show T.divW q = (1-T.A*T.radius q)*T.divRoot q-T.A*T.dRadiusDotRoot q from T.divProduct q hq]
  calc
    _ = (dual f q-T.footTrace q/2) +
      (T.footTrace q-(1-T.A*T.radius q)*T.divRoot q)/2 +
      (T.A*T.dRadiusDotRoot q)/2 := by ring
    _ ≤ T.B*T.radius q+(T.B*T.radius q+T.A*T.radius q*T.B)/2+
      (T.A*(T.B*T.radius q))/2 :=
        add_le_add (add_le_add h4 (div_le_div_of_nonneg_right ha (by norm_num)))
          (div_le_div_of_nonneg_right h6 (by norm_num))
    _ ≤ (2+T.A)*T.B*T.radius q := by
      have ht := mul_nonneg T.Bpos hr
      nlinarith only [ht]

end NonMongeCoulomb
