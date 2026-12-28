import RubinsteinDukeSimpleWalkScaling
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_sign_word_congr_support {A:Type*}[Field A](k:ℕ)(F G:List Bool→A)
    (h:∀ as,as.length=k→F as=G as):rdSignWordExpectation k F=rdSignWordExpectation k G:=by
  induction k generalizing F G with
  | zero=>exact h [] rfl
  | succ k ih=>
    simp only [rdSignWordExpectation]
    rw [ih _ _ (fun as ha=>h _ (by simp [ha])),ih _ _ (fun as ha=>h _ (by simp [ha]))]

noncomputable def rdWalkGridIncrementList (m:ℕ)(D:ℝ)(as:List Bool):ℕ→List ℝ
 | 0=>[]
 | r+1=>(rdSignWordTotal (as.take m):ℝ)/D :: rdWalkGridIncrementList m D (as.drop m) r

theorem rd_walk_grid_increment_length (m r:ℕ)(D:ℝ)(as:List Bool):
    (rdWalkGridIncrementList m D as r).length=r:=by
  induction r generalizing as with
  | zero=>rfl
  | succ r ih=>simp [rdWalkGridIncrementList,ih]

theorem rd_walk_grid_fourier_exact (m:ℕ)(D:ℝ)(θs:List ℝ):
    rdSignWordExpectation (θs.length*m)
      (fun as=>rdIncrementFourierTest θs (rdWalkGridIncrementList m D as θs.length))=
      (θs.map (fun θ=>(Real.cos (θ/D):ℂ)^m)).prod:=by
  induction θs with
  | nil=>simp [rdSignWordExpectation,rdIncrementFourierTest,rdWalkGridIncrementList]
  | cons θ θs ih=>
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.prod_cons]
    rw [add_comm (θs.length*m) m,rd_sign_word_append]
    have h1:∀ xs:List Bool,xs.length=m→
      rdSignWordExpectation (θs.length*m) (fun ys=>rdIncrementFourierTest (θ::θs) (rdWalkGridIncrementList m D (xs++ys) (θs.length+1)))=
      Complex.exp (((θ/D)*(rdSignWordTotal xs:ℝ):ℝ)*Complex.I)*
        (θs.map (fun θ=>(Real.cos (θ/D):ℂ)^m)).prod:=by
      intro xs hx
      rw [←ih,←rd_sign_word_smul]
      apply rd_sign_word_congr_support
      intro ys hy
      simp only [rdWalkGridIncrementList,rdIncrementFourierTest]
      rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),
          List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega),List.nil_append]
      congr 2
      push_cast
      ring
    have H:=rd_sign_word_congr_support m _ _ h1
    rw [H]
    rw [show (fun xs:List Bool=>Complex.exp (((θ/D)*(rdSignWordTotal xs:ℝ):ℝ)*Complex.I)*
      (θs.map (fun θ=>(Real.cos (θ/D):ℂ)^m)).prod)=
      (fun xs=>(θs.map (fun θ=>(Real.cos (θ/D):ℂ)^m)).prod*
        Complex.exp (((θ/D)*(rdSignWordTotal xs:ℝ):ℝ)*Complex.I)) by funext xs;ring,
      rd_sign_word_smul,rd_sign_word_characteristic_exact]
    ring

noncomputable def rdWalkVariance (d:ℝ):ℝ:=2*occDensity d*(1-occDensity d)

theorem rd_walk_variance_nonnegative (d:ℝ)(hd:0≤d):0≤rdWalkVariance d:=by
  obtain ⟨h0,h1⟩:=rdOccDensity_interval d hd
  unfold rdWalkVariance
  exact mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.mpr h1)

theorem rd_walk_grid_fourier_gaussian_limit (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)(θs:List ℝ)(hθ:θs.length=r):
    Tendsto (fun n=>rdSignWordExpectation (r*rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n)
      (fun as=>rdIncrementFourierTest θs
         (rdWalkGridIncrementList (rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n) (rdWalkDen n) as r))) atTop
      (𝓝 (rdGaussianJointIncrementFactor d (θs.map (fun θ=>(θ,T/(r:ℝ)))))):=by
  let τ:=T/(r:ℝ)
  have hτ:0≤τ:=by positivity
  have hs:=rd_walk_variance_nonnegative d hd
  have H:∀ n:ℕ,rdSignWordExpectation (r*rdWalkCount (rdWalkVariance d) τ n)
      (fun as=>rdIncrementFourierTest θs (rdWalkGridIncrementList (rdWalkCount (rdWalkVariance d) τ n) (rdWalkDen n) as r))=
       (θs.map (fun θ=>(Real.cos (θ/rdWalkDen n):ℂ)^(rdWalkCount (rdWalkVariance d) τ n))).prod:=by
    intro n;simpa [hθ] using rd_walk_grid_fourier_exact (rdWalkCount (rdWalkVariance d) τ n) (rdWalkDen n) θs
  suffices HL:Tendsto (fun n=>(θs.map (fun θ=>(Real.cos (θ/rdWalkDen n):ℂ)^(rdWalkCount (rdWalkVariance d) τ n))).prod) atTop
      (𝓝 (rdGaussianJointIncrementFactor d (θs.map (fun θ=>(θ,τ))))) from HL.congr (fun n=>(H n).symm)
  clear H hθ
  induction θs with
  | nil=>simp [rdGaussianJointIncrementFactor]
  | cons θ θs ih=>
    simp only [List.map_cons,List.prod_cons,rdGaussianJointIncrementFactor]
    have HL:=rd_cos_scaled_power_limit (rdWalkVariance d) τ hs hτ (fun _:ℕ=>θ) θ tendsto_const_nhds
    have HC:=Complex.continuous_ofReal.continuousAt.tendsto.comp HL
    have HC':Tendsto (fun n=>(Real.cos (θ/rdWalkDen n):ℂ)^(rdWalkCount (rdWalkVariance d) τ n))
      atTop (𝓝 (rdGaussianIncrementFactor d θ τ)):=by
      convert HC using 1
      · funext n;simp only [Function.comp_apply,Complex.ofReal_pow]
      · unfold rdGaussianIncrementFactor
        rw [Complex.ofReal_exp]
        congr 1
        congr 1
        unfold rdWalkVariance
        push_cast;ring
    rw [mul_comm (rdGaussianJointIncrementFactor d _) _]
    exact HC'.mul ih

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_grid_fourier_exact
#print axioms RubinsteinDuke.rd_walk_grid_fourier_gaussian_limit
