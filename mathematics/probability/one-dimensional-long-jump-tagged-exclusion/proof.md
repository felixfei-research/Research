# Invariance principles for a tagged particle in one-dimensional long-range asymmetric exclusion

Felix Dongting Fei · December 17, 2026

## Abstract

We prove the stationary path invariance principle for an ordinary tagged particle in one-dimensional asymmetric simple exclusion with asymmetric power-law jump rates of exponent 1+α, for 3/2 ≤ α ≤ 2. The limit is an α-stable Lévy process below α=2 and a Brownian motion at α=2, with the latter on the square-root logarithmically enhanced scale. This gives in particular the missing one-dimensional interval in Zhao's invariance principle. The key estimate subtracts a ballistic first-chaos corrector from the fluctuating drift; its residual is controlled by the symmetric one- and two-particle forms.

## 1. Model and result

Fix ρ∈(0,1), c₊,c₋≥0 with c₊≠c₋, and 3/2≤α≤2. For z in Z other than 0 set p(z)=c₊ z^(−1−α) for z>0 and p(z)=c₋ |z|^(−1−α) for z<0; set p(0)=0. At rate p(z) a particle at x attempts to move to x+z, and moves if that site is vacant. Initially sample the Bernoulli(ρ) product measure conditioned to have a particle at 0 and label this particle. Its position is X_t. Write m=Σ_z zp(z), which is finite and nonzero, and v=(1−ρ)m.

**Theorem.** Put A_T=T^(1/α) for α<2 and A_T=√(T log T) for α=2. On every finite interval [0,H], the processes (X_{Tt}−vTt)/A_T converge in law in the Skorokhod J₁ topology. For α<2 the limit is the Lévy process with characteristic exponent
$
ψ(θ)=(1−ρ)∫_R (e^{iθx}−1−iθx)(c₊1_{x>0}+c₋1_{x<0})|x|^{−1−α} dx .
$
Here E e^{iθY_t}=e^{tψ(θ)}. At α=2 the limit is Brownian motion with variance rate (1−ρ)(c₊+c₋)/2. Equivalently, with space normalization N and time N^α for α<2 the stable law is unchanged; with space N and time N²/log N for α=2 the variance rate is (1−ρ)(c₊+c₋), since A_{N²/log N}/N→√2.

Zhao [1, Theorem 2.4] proved the corresponding stationary invariance principle in dimension one for 0<α<3/2 and in higher dimensions for 0<α≤2. Remark 2.5 isolates the one-dimensional interval [3/2,2]. The exact overlap with the kernel in [1, the power-law kernel of §2] is c₊=1,c₋=0 (and reflection and deterministic rate multiples). This result concerns convergence in law, not convergence of actual second moments, and does not cover α>2, zero drift, or finite-range kernels.

## 2. Stationary environment and comparison of forms

Let η_t be the environment centered at the tag with the tag site suppressed. Its stationary law ν is the independent Bernoulli(ρ) law on Z_* = Z without 0 [1, §2]. Write χ=ρ(1−ρ), ξ_y=(η(y)−ρ)/√χ. Off-origin bulk jumps have generator Σ_{x,y∈Z_*}p(y−x)η(x)(1−η(y))(f(η^{x,y})−f(η)), where η^{x,y} swaps two occupations. The tag term is Σ_{z≠0}p(z)(1−η(z))(f(τ_zη)−f(η)). Under η(z)=0 its new coordinate y is η(y+z) at y≠−z, and is 0 at y=−z. Equivalently, before multiplication by 1−η(z) use the product-preserving coordinate permutation sending the old coordinate z to the new coordinate −z. Denote the full generator by L and its symmetric part by S. The energy −⟨g,Lg⟩ is one half the stationary integral of the jump rates times squared differences.

Use orthonormal chaoses indexed by subsets of Z_*: a coefficient g(A) multiplies ∏_{y∈A}ξ_y. For degrees one and two we identify with symmetric ordered tuples, allowing fixed combinatorial constants in norm bounds. Let E(k)=Σ_{z≠0}s(z)(1−cos zk), with s(z)=(p(z)+p(−z))/2. Near zero E(k) is comparable to |k|^α for α<2 and to k²log(2/|k|) for α=2, by splitting the sum at 1/|k|, using 1−cos u comparable to u² for |u|≤1. It is bounded below away from zero. For a coefficient f of degree n=1,2 let f⁰ denote its zero extension to free tuples on Z^n. Then
$
\|f\|_{-1,μ}²:=⟨f,(μ−S)^{-1}f⟩
≤ C ∫_{[-π,π]^n}\frac{|\widehat{f⁰}(k)|²}{μ+Σ_j E(k_j)}\,dk .
$ 
The same bound with summed right hand sides holds for a sum of these degrees.

Here are the details of comparison. The bulk energy alone equals the symmetric exclusion form, since the invariant product law and the antisymmetry of rates leave exactly the symmetrized rates in the squared-difference form. That form preserves degree and moves each ordered coordinate to an unoccupied nonzero site. Extend a test function by assigning each free tuple a good representative, identity on good tuples, with each coordinate moved a bounded distance: for example assign sequentially the first available nonzero site among x,x+1,x+2. The map has uniformly bounded fibers. Each free edge changes one coordinate, by z. For large |z| move the unchanged coordinate if necessary to a nearby temporary site distinct from the initial and final positions of the moving coordinate and from 0. Make the long jump (length z plus a bounded correction), then move the unchanged coordinate to its final site. All temporary moves have bounded length. For bounded |z|, the moving coordinate's endpoints are within a bounded interval of one another. If coordinates are far apart use independent direct adjustments; otherwise choose two spare sites within the same bounded enlargement, move the coordinates there and then to their destinations without collision. These paths have bounded length. For a given long edge, both original free moving-coordinate endpoints and the unchanged coordinate are within bounded distance of the respective path coordinates, so there are only boundedly many free edges using it; the two long rates are comparable. For a fixed short path edge in the large-|z| case, all the original positions except at most the remote endpoint of the moving coordinate are within bounded distance of the path coordinates at that edge. Summing its weights over the remaining endpoint gives at most CΣ_z s(z). Every allowed bounded displacement has a positive rate bounded below. Cauchy–Schwarz along the paths therefore bounds the free energy of the extension by the true bulk energy. Symmetrize the extension if needed. Pairing f⁰ with this extension gives exactly the true pairing, up to the fixed normalization for ordered tuples. The variational norm with the μ mass term proves the claim.

## 3. A ballistic corrector for the fluctuating velocity

The tag has instantaneous compensated velocity v+F, where F=−√χ Σ_z zp(z)ξ_z. Let f denote its first-chaos coefficients, extended by f(0)=0. Choose a nearest-neighbor coefficient walk B of mean ρm. Our coefficient convention is (Bg)(y)=Σ_h r(h)(g(y−h)−g(y)), with r(1),r(−1)>0 and r(1)−r(−1)=ρm. Set u=(λ−B)^{-1}f on Z, and g=u−u(0)δ₀. The same letter g denotes the corresponding environment observable. The biased walk is transient and its Green kernel is uniformly bounded by its value at zero, by the hitting-time decomposition. As f∈ℓ¹, this yields ||u||∞≤C and u∈ℓ¹ for λ>0. The symbol of λ−B has modulus at least c(λ+|k|) on [−π,π] for 0<λ≤1. Consequently
$
|\widehat g(k)|≤ C/(λ+|k|),\quad
\|g\|_2²≤C/λ,\qquad \|g(\cdot-z)-g\|_2²≤ C|z|\quad (z≠0).
$
The last bound follows by integrating min(|zk|²,1)/k². The bulk energy of g is bounded by C∫E(k)/k² dk, which is finite. A tag permutation differs from a full translation only at the suppressed and pinned sites; the resulting coefficient difference has square norm at most C(|z|+1). Thus the tag energy is bounded by CΣ_z p(z)(|z|+1). In particular the true energy of g is bounded uniformly in λ.

Write F+Lg=λg+b_λ. We prove, for 0<μ≤1/2,
$
\|b_λ\|_2≤C,\qquad
\|b_λ\|_{-1,μ}²≤ C[I_α(μ)+λ²/μ],\qquad
I_α(μ)=1+∬\frac{dk\,dl}{μ+E(k)+E(l)} .
$
Here and below constants are independent of small λ,μ. I_α is bounded for α<2; at α=2 it is O(1+log log(e²/μ)), by the two-dimensional radial integral with denominator comparable near zero to μ+r² log(2/r).

### First-chaos part

The full off-origin formula at output site y is Qg(y)+a_g(y), where (Qg)(y)=Σ_h q(h)(g(y−h)−g(y)), q(h)=p(h)+(1−ρ)p(−h), and
$
a_g(y)=[ρp(y)+(1−ρ)p(−y)]g(y)
       +(1−ρ)p(y)g(−y)
       −(1−2ρ)p(y)[g(−y)−g(y)] .
$
Indeed, the linear projection of η(x)(1−η(y)) is √χ[(1−ρ)ξ_x−ρξ_y]; removing jumps involving 0 gives the first term in a_g. The homogeneous tag part is the reverse shift with rate (1−ρ)p, and rewriting the pinned coordinate, using ξ_z²=1+(1−2ρ)ξ_z/√χ, gives the latter two terms. For zero extension to the full line the correction is a_g on Z_* and −Qg(0) at 0. Algebraically the three local terms combine to (1−ρ)(p(y)+p(−y))g(y)+ρp(y)g(−y). Summing and changing y to −y in the second term gives Σ_y[p(−y)+(1−ρ)p(y)]g(y)=Qg(0). The extended correction thus has zero mass, and its absolute first moment is bounded uniformly. Its Fourier transform is O(|k|).

The two coefficient walks Q and B have the same mean ρm. Taylor subtraction, splitting jumps at 1/|k|, bounds their symbol difference by C E(k). Since (λ−B)u=f and g=u−u(0)δ₀, the full first-chaos residual is (Q−B)g plus the preceding zero-mass correction plus u(0)(λ−B)δ₀. The term with Bδ₀ has zero mass and uniformly bounded first moment. The remaining mass term is bounded in squared free massive norm by Cλ²/μ. Both E(k)/(λ+|k|) and |k| give uniformly bounded squared integrals after division by μ+E(k), as well as uniformly bounded L² norms. The comparison of forms proves the assertion for the first-chaos part.

### Second-chaos part

For an unordered pair x,y∈Z_*, x≠y, the bulk coefficient is −√χ[p(y−x)−p(x−y)](g(y)−g(x)). On the full pair lattice its Fourier transform is, up to a fixed scalar and Fourier sign, \widehat g(P+Q)Σ_z a(z)[sin(zP)+sin(zQ)], where a(z)=(p(z)−p(−z))/2. Indeed expand g(y)−g(x), substitute y=x+z, and apply oddness of a to each one-coordinate Fourier factor. The sine sum has absolute value at most |z| dist(P+Q,2πZ) because z is integral and sin(zP)=−sin(z(−P)). Thus the transform is uniformly bounded by the corrector bound and Σ|za(z)|<∞. Removing the rows with x=0 or y=0 changes it by terms of uniformly bounded ℓ¹ norm; the diagonal was already zero.

For a tag jump z the two-chaos part is −√χ p(z) times the pair coefficient pinned at z with free coordinate y≠0,z and coefficient g(y−z)−g(y). This follows by expanding the centered vacancy factor after using the permutation; the term multiplying ξ_z² contributes no second chaos. Extend the unmasked anchor to all y. Its Fourier transform is, up to symmetrization and convention, e^{izP}(e^{izQ}−1)\widehat g(Q). Its absolute value after summing over jumps with rates is at most CΣ_z p(z)|z|. The two removed rows per anchor are individual entries of size at most Cp(z), whence the masks have bounded total ℓ¹ norm. No degree higher than two occurs. Boundedness of all these Fourier transforms gives both the stated L² bound and the massive bound by the preceding comparison.

## 4. Uniform negligibility of the integrated drift

The standard stationary forward–backward maximal inequality in massive energy norm gives, for L² observables h and t>0,
$
E_ν\sup_{0≤u≤t}|∫_0^u h(η_s)ds|²≤Ct\|h\|_{-1,1/t}².
$
For clarity, solve w=(t^{-1}−S)^{-1}h; write h=t^{-1}w−Sw, and express the integral of Sw by adding forward and backward Dynkin formulas over the fixed horizon t. Their martingales have quadratic mean bounded by 2t⟨w,−Sw⟩. The mass term is bounded by ||w||², giving the inequality. In the application h has degree at most two. The symmetric bulk generator is bounded on each fixed degree (total outgoing rates are bounded by degree times Σ_z p(z)); the tag part of S is bounded on L², since the permutation preserves ν, the vacancy factor is bounded, and the rates are summable. In the same way the full L maps a fixed number of degrees to the neighboring degrees by bounded operators. To see the only non-preserving bulk estimate, the raising block for inserted x attaches to one of at most n previously present sites y with weight bounded by C|a(x−y)|; row and column sums are bounded by constants depending only on n and Σ|a|. The lowering block is its negative adjoint. Thus finite-chaos cylinder truncations converge in the generator graph on each bounded collection of degrees. The formal symmetric operator is the bounded tag perturbation of the self-adjoint bulk direct sum, and finite-chaos cylinders are a core; approximating in its energy domain justifies the forward–backward formulas. The ordinary Dynkin formula for g is justified by the same fixed-degree approximation. On cylinders the generator formulas follow from the graphical dynamics and summability of rates.

Take μ=1/T. For α<2 choose λ=1/T; at α=2 choose λ=√(log T)/T. On a fixed macroscopic horizon H, use the inequality with t=HT (the massive norms at 1/(HT) and 1/T differ by at most a fixed factor). The residual sup has squared mean O_H(T) below the endpoint and O_H(T[1+log log T]) at it (the extra contribution Tλ²/μ is bounded by C log T). The corrector martingale has squared maximal mean O_H(T) by its energy. Stationarity bounds the squared maximal integral of λg by C_H T²λ. All are o(A_T²).

It remains to control g(η_s) itself uniformly in time. For fixed stationary time it is a sum of independent bounded centered variables with squared coefficient norm ≤C/λ, so the probability of exceeding εA_T is at most 2exp(−cε²λ A_T²). Because λ A_T²/log T→∞, a union bound controls integer times s≤HT. On each unit interval the corrector Dynkin martingale has uniformly bounded r-th maximal moment for any fixed 2<r<2α. Indeed, its bracket density is the nonnegative stationary carré du champ, with uniformly bounded mean from the energy estimate. This density has degree at most three, and all its L^q norms for fixed finite q are bounded in terms of its L¹ norm by product-measure hypercontractivity and interpolation (apply first to partial sums of the nonnegative jump terms and pass to the limit). A bulk jump changes g by a bounded amount, hence its r-th jump moment intensity is bounded by a constant times its quadratic intensity. A tag jump's coefficient difference has squared norm at most C(|z|+1), so its r-th intensity is at most C_r Σ_z p(z)(|z|+1)^{r/2}<∞ after stationary expectation. The martingale maximal moment estimate now follows from the martingale moment inequality with predictable quadratic bracket and r-th jump compensator. Also Lg=λg+b_λ−F has uniformly bounded L² norm and degree at most two, hence uniformly bounded L^r norm. Jensen bounds the corresponding unit-interval drift. A union bound for the resulting increments gives O_H(T/A_T^r)→0. Consequently sup_{s≤HT}|g(η_s)|/A_T→0 in probability. The Dynkin identity and the preceding bounds prove
$
A_T^{-1}\sup_{0≤t≤H}|∫_0^{Tt}F(η_s)ds|\longrightarrow 0
$
in probability.

## 5. The compensated jump limit

Let M_t=X_t−vt−∫_0^tF(η_s)ds. Its marked jump rates are p(z)(1−η_s(z)); the finite absolute first moment makes M an integrable compensated martingale. For fixed θ write A=A_T and set
$
K_T(t)=∫_0^{Tt}Σ_z p(z)(1−η_s(z))(e^{iθ z/A}−1−iθ z/A)ds .
$
The complex process exp(iθM_{Tt}/A−K_T(t)) is a true martingale on each fixed horizon: the real part of its negative compensating exponent is bounded deterministically there by C_H Σ_z T p(z)min((z/A)²,1)≤C_H. Independence under ν gives the instantaneous centered exponent variance bound; by stationarity and Cauchy–Schwarz, the squared mean of the supremum of |K_T(t)−EK_T(t)| is at most
$
C_H T²[A^{-4}Σ_{1≤z≤A}z^{2−2α}+A^{-1−2α}]=o(1).
$
The small-jump sum grows at most logarithmically at α=3/2 and is bounded for larger α. For α<2, the mean exponent per macroscopic time tends to ψ(θ) by Riemann sums using the integrable bounds of order |x|² at zero and |x|+1 at infinity. For α=2 the part |z|≤A has quadratic sum (c₊+c₋)log A+O(1), the small-jump third-order Taylor error is O(T/A²), and the part beyond A is also O(T/A²). Since T log A/A²→1/2, the limiting exponent is −θ²(1−ρ)(c₊+c₋)/4.

For deterministic s<t, divide the exponential martingale by its nonzero value at s. Its increment ratio has conditional expectation 1 and is bounded on [0,H]. Replacing the compensator increment by (t−s)ψ(θ), or by the Brownian exponent at α=2, is valid in L¹ by the preceding convergence and the bounded real parts. This gives convergence of the conditional characteristic function in L¹ to the deterministic limiting increment characteristic function. Iterating proves convergence of finite-dimensional distributions.

For tightness truncate M to jumps |z|≤A, compensating them separately. Its rescaled predictable quadratic bracket grows at a bounded rate on macroscopic time intervals by the deterministic truncated quadratic sum. The rate of removed jumps on the macroscopic scale is bounded and tends to zero at α=2; the removed compensating drift has bounded slope and likewise vanishes at α=2. These facts imply the stopping-time increment condition of Aldous. For compact containment the short martingale satisfies the L² maximal inequality, and the removed jumps have uniformly tight total absolute size on the rescaled interval, by TΣ_{|z|>A}(|z|/A)p(z)≤C. Thus the paths are J₁-tight. The limiting processes are stochastically continuous, so these estimates and the finite-dimensional convergence identify the J₁ limit. The uniform-in-probability drift estimate transfers the conclusion from M to X−vt.

## Reference

[1] Linjie Zhao, “The motion of the tagged particle in the asymmetric exclusion process with long jumps,” Bernoulli 30 (2024), 2399–2422. arXiv:2301.00398.
