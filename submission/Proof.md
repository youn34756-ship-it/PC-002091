# Critical-scale counting and escape of mass for rectangular boxes

## 1. Statement

**Two results for [PC-2091](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2091).** The estimates below hold on a common set of full measure. The [explicit family theorem](ExplicitFamily.md) also gives a specified vector in every dimension and an injectively parametrized family of simultaneously and individually badly approximable ratios for which the same bounds hold without any exceptional parameters. The family is built using the finite lists below. We do not assert that bad approximability alone suffices or establish the estimates for a prescribed algebraic vector.

### Quantitative almost-everywhere theorem

[Lean statement and proof](../Metric.lean) · [Definition of the joint conclusion](PC2091.lean) · [Expanded formulas](../statement.txt)

Put $D=d-1$, $\delta=1/(1000d)$ and $n=d-2$. There is a set $\mathcal E_d\subset(0,\infty)^D$ of Lebesgue measure zero and Hausdorff dimension at most $D-\delta$ with the following property. For **every** $r\in(0,\infty)^D\setminus\mathcal E_d$ and **every** $b>0$, set $y=(r,1)$, $x=by$ and $Q(u,v)=\sum_{j=1}^d x_j(u_j^2-v_j^2)$.

For any fixed complex Schwartz weights $F$ on $\mathbb R^{2d}$ and $\psi$ on $\mathbb R$, as real $M\to\infty$, uniformly in real $1\le L\le M^{d-2}$,

$$
\begin{aligned}
\sum_{m\in\mathbb Z^{2d}} F(m/M)\psi(LQ(m))
={}& \frac{M^{2d-2}}L\left(\int_{\mathbb R}\psi\right)
       \int_{Q=0}\frac{F}{|\nabla Q|}\,dS\\
 &+ M^d\psi(0)\sum_{\sigma\in\{\pm1\}^d}
           \int_{\mathbb R^d} F(u,\sigma u)\,du
 + O_{x,F,\psi}\left(\frac{M^{2d-2-1/5}}L\right).
\end{aligned}
$$

Here signs act coordinatewise. For the row lattices and product $\alpha_d$ in the question we also have

$$
\frac1L\int_{M^{-1-\eta}<|\xi|\le L}
  \alpha_d(g_0 n(\xi)a(\log M))^\beta\,d\xi
\ll_x 1+\frac{M^{d-2-1/5}}L
\qquad (1\le L\le M^{d-2+1/20}),
$$

with $\beta=1+\delta$, $\eta=\theta=1/20$ and $\tau=1/5$. The range of $L$ in this second bound is longer than the counting range. The exceptional set is chosen before $b,F,\psi$. The constants and starting scales may depend on $d,x$ and, for the count, on the two weights. They are independent of $L$.

At $L=M^{d-2}$ both main terms have prefactor $M^d$ and the error is $O_{x,F,\psi}(M^{d-1/5})=o(M^d)$. More generally, divide the count and its two displayed terms by $M^d$ and take $L=\lambda M^{d-2}$ for $\lambda_0\le\lambda\le1$, with fixed $\lambda_0>0$. The absolute error is at most $C_{x,F,\psi}\lambda_0^{-1} M^{-1/5}$, even if the main terms cancel. The normalized height moment is then bounded by $C_x(1+\lambda_0^{-1}M^{-1/5})$.

### Relation to earlier results

**Flat tori.** [Kim, Marklof and Welsh, §1.1, p. 3](https://arxiv.org/pdf/2601.03209#page=3) credit VanderKam [Van99b, Van99a, Van00] with almost-all results for flat tori in dimensions at least four. We use their account of these works. A full-measure statement in the space of general quadratic forms alone does not restrict to the lower-dimensional diagonal family. For example, [Blomer and Li, p. 3](https://arxiv.org/pdf/2211.02469#page=3) distinguish the ten coefficients in the general four-variable case from the four diagonal coefficients.

**Rectangular tori.** [Blomer and Li, arXiv:2211.02469v2, Theorems 2 and 5](https://arxiv.org/pdf/2211.02469#page=3) directly cover the diagonal pair problem. Set their degree to $2$, their number of variables to our $d$, and their correlation order to $2$. Theorem 2 applies for $d\ge4$ and Theorem 5 even covers $d=3$. Their (1.2) uses distinct indices, positive integer vectors and unfolded levels proportional to $Q_0(u)^{d/2}$, where $Q_0(u)=\sum_j x_j u_j^2$. Their (1.4) already gives a power saving in mean square over coefficients for a fixed spacing box. Moreover [§3 and Proposition 1(a)](https://arxiv.org/pdf/2211.02469#page=7) use smooth, localized weights on distinct vectors and the raw difference scaled by $M^{d-2}$. Thus both almost-everywhere pair correlation and a quantitative treatment of the critical scale have precedents.

**What is added here.** For each admissible ratio the count has an explicit error bound simultaneously over the continuum $1\le L\le M^{d-2}$, with an arbitrary fixed joint Schwartz weight on the full signed lattice. The sign graphs are retained explicitly. A fixed critical-scale test would have to vary with $L/M^{d-2}$ to estimate this entire range, so a saving for a fixed test alone gives no such uniform constant. We make no claim of an improved exponent for the earlier mean-square statistic.

The separate height estimate controls the product of inverse shortest row lengths to a power strictly larger than one on both time rays. [Kim, Marklof and Welsh, Theorem 1.3 and (1.14), pp. 5–6](https://arxiv.org/pdf/2601.03209#page=5) prove the corresponding estimate in dimension three under Diophantine assumptions and discuss higher dimensions. The pair-correlation results above do not state this moment bound. We obtain it for $d\ge4$ on the same set of ratios as the count, up to $M^{d-2+1/20}$. These comparisons concern the cited statements only. [M21](https://openquantumproblems.com/p/M21) concerns triple correlation on flat two-tori, outside this claim.

### Construction of the exceptional set

We use an auxiliary condition (G) to specify a common exceptional set. Its finite lists encode large values of the two tests in Section 4. An [explicit recursion](ExplicitFamily.md#3-recursion) certifies particular vectors that avoid them. We have no independent arithmetic characterization of all vectors that avoid them. Applying the almost-everywhere conclusion requires no enumeration. It does not decide membership for an individual ratio vector.

Put $B=100(n+2)$. For positive integers $A$ and $k$, put $\ell=\lfloor k/B\rfloor$. List the vectors of integers $0\le p_i<A2^k$ in lexicographic order, retaining those for which **scoresQ** at $(n,\ell,p)$ is at least **thresholdInt** at $(n,\ell)$. Retain only the first $2^{\lfloor(D-\delta)k\rfloor}$ survivors, or all of them if fewer survive. Call this list $\mathcal P_{n,A,k}$. To be precise, even away from multiples of $B$, the evaluation argument is $p/2^{B\ell}$. Only multiples of $B$ are used for the pointwise estimates.

**Condition (G).** For each positive integer $A$ and every sufficiently large $k$ depending on $A$, require

$$
  \forall p\in\mathcal P_{n,A,k},\qquad
  \max_i |2^k r_i-p_i|\ \ge 1.
$$

Here **thresholdInt** is $\lceil (2^\ell)^{n-1/4}\rceil$. Appendix B specifies **scoresQ** completely. The lists are designed using rational models of the periodic tests below. They do not use $F$, $\psi$, the spectrum of the box to be tested, or an oracle for a real integral. The condition is costly to test even at a single scale. No claim is made that a familiar finite-type hypothesis suffices.

Take $\mathcal E_d$ to be the set of positive ratios failing (G). For fixed $A,k$, the open forbidden cubes number at most $2^{(D-\delta)k}$ and have diameter $2^{1-k}$ in the sup metric. For $s>D-\delta$ their total $s$-cost over $k\ge K$ tends to zero by a geometric series. For each $A$ this covers the set failing the eventual exclusion. A countable union over $A$ proves that the exceptional set has Hausdorff dimension at most $D-\delta$. In particular (G) holds almost everywhere. The same ratios work simultaneously for every positive $x_d$ and all pairs of Schwartz weights. See [arithmeticDimension](ArithmeticDimension.lean) and [pc2091AlmostEverywhere](PC2091.lean).

Sections 2–4 prove uniform bounds outside this set. Section 5 gives the height moment and Sections 6–7 derive the count. The appendices describe the corresponding Lean arguments.

## 2. The periodic tests

Write $e(s)=\exp(2\pi i s)$. Work at dyadic $N=2^\ell$, covering every real $N\le M\le 2N$. The asymptotic estimates in Sections 2–4 are for sufficiently large $N$. The list algorithm in Appendix B remains defined also at $\ell=0$. Set

$$
R=\lceil N^{1+\delta}\rceil,\quad H=2R+1,\quad
t_0=2^{-\lceil 1.1\ell\rceil},\quad
U=2^{\lceil(d-2+1/10)\ell\rceil}.
$$

For each pair of integers $|a|,|b|\le N^{3\delta}$ use

$$
h_{a,b}(s)=N^{-1}\sum_{|u|,|v|\le R}
 e\left((au+bv)/H+(u^2-v^2)s\right).
$$

Also use the single positive periodic test

$$
h_*(s)=A_N(s)^\beta,\qquad
A_N(s)=\max_{(q,p)\in\mathbb Z^2\setminus\{0\}}
\left[(q/N)^2+N^2(qs-p)^2\right]^{-1/2}.
$$

All tests are continuous of period one. Let $W=N^{1/(100d)}$. We claim uniformly that

$$
\|h\|_2\ll W,\qquad
\sum_{n\ne0}\frac{|\widehat h(n)|}{\sqrt{|n|}}\ll W\sqrt{1+\log N},
\qquad
\|h\|_\infty\ll N^2,\quad {\rm Lip}(h)\ll N^6. \tag{1}
$$

For the exponential polynomials, the zero coefficient is $O(R/N)$. For $n\ne0$, the multiplicity of $u^2-v^2=n$ is at most twice the divisor count of $|n|$ by the factorization $(u-v)(u+v)$. This is $O_\delta(N^\delta)$ for $|n|\le R^2$ by the elementary divisor bound. Indeed for any positive exponent $\epsilon$, $j+1\le p^{\epsilon j}$ for all large primes, and each of the finitely many remaining primes costs a constant. The sum of multiplicities is at most $H^2$. Parseval now gives squared norm $O(N^{3\delta})$. Differentiating the finite sum proves the Lipschitz bound.

For $A_N$, the term $q=0$ supplies $1/N$, and $A_N\le N$. Only $1\le q\le N^2$ and the nearest integers $p$ need be considered besides that term. For $1\le Y\le N$, the event $A_N\ge Y$ requires some $1\le q\le N/Y$ with $\|qs\|_{\mathbb R/\mathbb Z}\le 1/(NY)$. Its measure on a period is at most $2/Y^2$. Layer integration gives

$$
\int_0^1 h_* \ll 1,\qquad \int_0^1 h_*^2\ll_\delta N^{2\delta}.
$$

For fixed integers $(q,p)$ with $q\ge1$ the corresponding candidate for $h_*$ has derivative bounded by $\beta N q (N/q)^{\beta+1}\ll N^4$ by differentiating its length. Taking the supremum preserves this uniform Lipschitz bound, including at switches of the nearest integer. Finally Cauchy–Schwarz and Parseval up to $|n|=N^{10}$ give the weighted sum in (1) there. Beyond this point the polynomial tests have no modes, and the height test has coefficients $\ll N^4/|n|$ by integration by parts. This proves (1).

Use all products $P(t,r)=\prod_{j\le d} h_j(t y_j)$, independently choosing a polynomial test or the height test at each index and optionally replacing each factor by its time reversal $h_j(-s)$. There are $O_d(N^{6d\delta})$ products. Write $\mu_j=\int_0^1 h_j$ and $m_P=\prod_j\mu_j$. Constants may depend on $d$ and a fixed integer $A\ge2$. In estimates involving $r$, take the product measure with factors $\rho(r_j)\,dr_j$, where $\rho$ is nonnegative, smooth, compactly supported, and at least one on $[0,A+1]$. Denote integration in this finite measure by $\mathbb E$.

## 3. Two time ranges

For $t_0\le s\le1$, integration over each independent ratio gives $\int |h_j(sr_j)|\rho(r_j)\,dr_j\ll W s^{-1/2}$ by Cauchy–Schwarz and periodicity. On $[s,2s]$ the integral of $|h_d(t)|$ is $\ll W\sqrt s$. Hence by summing dyadic intervals,

$$
\mathbb E\int_{t_0}^1 |P(t,r)|\,dt
 \ll W^d t_0^{1-d/2}\ll N^{1/100+1.1(d/2-1)}. \tag{2}
$$

For **any** interval $I\subset[1,1+U]$,

$$
\mathbb E\left|\int_I (P(t,r)-m_P)\,dt\right|^2
  \ll N^{1/20}|I|. \tag{3}
$$

For length at most one, apply Cauchy–Schwarz in $t$ first. Each averaged squared factor costs $O(W^2)$ since $t\ge1$, and the integral in $t$ of the last squared factor costs $O(W^2)$ as well.

For longer intervals telescope the product against its means, replacing factors in order from 1 to $d$. The final term with only $h_d(t)-\mu_d$ varying has integral $O(W^d)$ by periodicity. In any earlier term let $j<d$ be the centered index. In the squared integral at times $t,s$, each ratio factor other than $j$ costs $O(W^2)$ by Cauchy–Schwarz, including any constant factors. The $j$ factor contributes a covariance bounded in modulus by

$$
C_\rho\sum_{n,m\ne0}|c_n c_m|(1+|nt-ms|)^{-2},\qquad
 c_n=\widehat h_j(n).
$$

This follows by Fourier expansion and two integrations by parts in $\rho$. One can first use Fejér sums converging uniformly and then the displayed majorant with the unmodified coefficient moduli.

It remains to integrate against $f(t)f(s)$, $f=|h_d|$. The kernel $K=(1+|nt-ms|)^{-2}$ has row integrals bounded by $2/|m|$ and column integrals by $2/|n|$. Integrate the inequality

$$
2\sqrt{|nm|}f(t)f(s)\le |m|f(t)^2+|n|f(s)^2
$$

against $K$. This gives an upper bound $2\|f\|_{L^2(I)}^2/\sqrt{|nm|}$ for each kernel integral. Now $\|f\|_{L^2(I)}^2\ll |I|W^2$. Summing by (1) gives $O(|I|W^{2d}(1+\log N))$ for the squared integral of each term. Cauchy–Schwarz over the $d$ terms proves (3), since $W^{2d}=N^{1/50}$.

## 4. Uniformity and the rational lists

Put $B=100d$, $k=B\ell$, $h=2^{-k}$. For each product use the two scores

$$
Z_1(P,r)=\int_{t_0}^1 |P|\,dt,\qquad
Z_2(P,r)=\max_{0\le j\le U/h}
  \left|\int_1^{1+jh}(P-m_P)\,dt\right|.
$$

The prefix ending at any such mesh point splits into at most one dyadic node per depth in the binary partition of $[1,1+U]$ down to mesh $h$. Hence its squared modulus is bounded by the number of levels times the sum of squared integrals over **all** nodes. At each level the lengths sum to $U$, so (3) gives

$$
\mathbb E Z_2(P,r)^2 \ll (1+\log N)^2 U N^{1/20}.
$$

Let $Z$ be the maximum of both scores over the tests, and set $E=N^{d-2-1/4}$. From (2), the last display and the union bound,

$$
\begin{aligned}
{\rm vol}\{r\in[0,A+1]^D:Z(r)\ge E/2\}
&\ll N^{.006}\left(
  N^{.01+1.1(d/2-1)}/E+
  (1+\log N)^2 N^{d-2+.1+.05}/E^2\right)\\
&\ll N^{-1/2}. \tag{4}
\end{aligned}
$$

The largest exponents before logarithms are $-.634$ and $-1.344$, both at $d=4$.

Here are details of the passage from (4) to the pointwise assertion, since a measure-zero exception by itself would not suffice. The tests are fixed independently of $F,\psi,M,L$ within the dyadic block. On the full box and $|t|\le1+U$ the suprema and Lipschitz constants in $(t,r)$ of the products are at most $N^{6d}$ for large $N$, by (1) and the product rule for differences. The scores and their maximum have Lipschitz constants at most $N^{8d}$ in $r$ for the sup metric.

Partition $[0,A)^D$ into half-open cells of side $h$ with lower corners $p/2^k$. Choose an integer $A\ge2$ with $A>\max_i r_i$. At each corner evaluate the rational approximation $\widetilde Z$ of Appendix B. Mark the corner if $\widetilde Z\ge\lceil E\rceil$. For all sufficiently large $\ell$, its error at the corner is at most one and the variation of $Z$ inside the cell is at most $N^{8d}h\le1$. Thus every marked cell is contained in the exceptional set in (4), while every point of the box with $Z>2E$ lies in a marked cell. The number of marks is at most

$$
C_{d,A} 2^{Dk} N^{-1/2}=C_{d,A} 2^{(D-1/(2B))k}.
$$

Since $1/(2B)>\delta$, eventually every mark survives the list cutoff, including the integer rounding of the exponent. The lower corner selected by $p_i=\lfloor 2^k r_i\rfloor$ satisfies $\max_i|2^k r_i-p_i|<1$. Condition (G) precludes its presence in that list for all sufficiently large $\ell$. This is the only point where the hypothesis on the specific ratios enters.

Consequently $Z\le2E$. Moving any time endpoint by at most $h$ costs $o(1)$ by the supremum bound. We have proved, for every product,

$$
\int_{t_0}^1 |P|\,dt\ll E,\qquad
\sup_{1\le T\le 1+U}\left|\int_1^T(P-m_P)\,dt\right|\ll E. \tag{5}
$$

**Direct measure argument.** The almost-everywhere conclusion can also be seen without computing any list. For each fixed box the sum of the volumes in (4) over $\ell\ge\ell_0$ is $O_{d,A}(2^{-\ell_0/2})$. Outside a null limsup set, eventually $Z<E/2$ on every dyadic block. The same mesh-to-real endpoint argument gives (5), and taking a countable union over integer boxes suffices. This is a separate proof of the measure assertion. The list argument above additionally supplies the stated Hausdorff bound via Section 1 and is the route used in Lean.

## 5. Escape of mass

A row $(q,-p)$ in factor $j$ has squared length

$$
(q\sqrt{x_j}/M)^2 + (M/\sqrt{x_j})^2(q x_j \xi-p)^2.
$$

Since $N\le M\le2N$ this is comparable, with constants depending only on $x$, to $(q/N)^2+N^2(q y_j t-p)^2$ where $t=x_d\xi$. Therefore the integrand is $\ll_x\prod_j h_*(t y_j)$. Eventually $x_d M^{-1-1/20}\ge t_0$ and $x_d M^{d-2+1/20}\le U$. The mean product is bounded by the first moment in Section 2. Positivity and (5) give the integral bound $O_x(L+E)$ before division by $L$, proving the companion assertion.

## 6. Transfer to all Schwartz weights

Write $Q_y$ for $Q/x_d$ and define

$$
\Theta(t)=M^{-d}\sum_{m\in\mathbb Z^{2d}}F(m/M)e(tQ_y(m)),\qquad
a=M^{-d}\sum_{u,v:\ u_j^2=v_j^2\ \forall j}F(u/M,v/M).
$$

The meaning of $a$ is the constant coefficient on the full $d$-torus, before restricting frequencies to the line $ty$. In particular $|a|\ll_F1$. We claim

$$
\sup_{t_0\le T\le U}\left|\int_{t_0}^T(\Theta(\pm t)-a)\,dt\right|
\ll_{x,F} N^{d-2-1/5}. \tag{6}
$$

Multiply the sample $F(m/M)$ by a smooth cutoff $\chi(m/R)$ supported in the open unit cube about zero of sup radius one and equal to one on the concentric half cube. This changes both normalized sums by $O_{F,J}(N^{-J})$ for every $J$, uniformly in time, since $R/M\gg N^\delta$. Expand the resulting array on $[-R,R]^{2d}$ by the discrete Fourier transform with period $H$ in each variable, with normalized forward coefficients $c_\nu$ and inverse phases $e(\nu\cdot m/H)$.

Each coefficient is bounded by $\|F\|_\infty\|\chi\|_\infty$. For a centered index with $|\nu_i|>N^{3\delta}$, take $s$ periodic differences in that coordinate. Each difference of order $s$ costs $O_{s,F}(N^{-s})$ by smoothness and the cutoff at the boundary. Division by $|e(\nu_i/H)-1|^s$ yields

$$
|c_\nu|\ll_{s,F}\left(\frac H{N|\nu_i|}\right)^s\ll_{s,F}N^{-2\delta s}.
$$

There are polynomially many indices and sample points, so all discarded modes together cost less than any negative power, even integrated over length $U$. Each remaining mode gives $(N/M)^d P(\pm t,r)$, and for the restricted diagonal exactly $(N/M)^d m_P$. Thus (5) applies simultaneously, with the additional short-interval cost $|m_P|\ll W^d$. The sum over modes costs $O(N^{.006})$, absorbed since $1/4-.006>1/5$. This proves (6) for all real $M$ without an exceptional set depending on the weights.

## 7. The central integral and the two main terms

Put $\phi(s)=\psi(x_d s)$, $\widehat\phi(z)=\int \phi(s)e(-zs)\,ds$. Fourier inversion writes the requested count as

$$
S=\frac{M^d}{L}\int_{\mathbb R}\widehat\phi(t/L)\Theta(t)\,dt.
$$

First restrict to $|t|\le t_0$ and use Poisson summation at mesh $1/M$. For $\lambda=M^2t$, write $J(\lambda)=\int F(z)e(\lambda Q_y(z))\,dz$. Then

$$
\Theta(t)=M^d J(M^2t)+O_{F,y,K}(M^{-K})
$$

for every $K$. Indeed the Fourier transform of $F(z)e(\lambda Q_y(z))$ at $M b$, $0\ne b\in\mathbb Z^{2d}$, is bounded by $C_s(1+|\lambda|)^s(M|b|)^{-s}$ using $s$ derivatives, and $1+|\lambda|\ll M^{.9}$ here. Take $s$ large enough to sum and absorb $M^d$.

We record the justification of the density at the cone vertex. The nondegenerate quadratic oscillatory integral obeys $|J(\lambda)|\ll(1+|\lambda|)^{-d}$. For $|\lambda|\ge1$ this follows by multiplying by $\exp(-\epsilon |z|^2)$, expanding $F$ by Fourier inversion and evaluating the $2d$ one-dimensional Gaussian transforms, each bounded uniformly by $C_y|\lambda|^{-1/2}$, then letting $\epsilon$ decrease to zero. The pushforward of $F(z)\,dz$ by $Q_y$ has a continuous density at zero. Indeed rescale the two vectors by the positive square roots of $y_j$, and take their squared radii $a',b'$. The radial density is a constant times $(a'b')^{d/2-1}$ times a rapidly decreasing angular average. Extend it by zero past either axis and integrate along $a'-b'=s$. Dominated convergence gives continuity, and the same change of variables away from the origin identifies the value at zero with the surface integral with denominator $|\nabla Q_y|$. The origin contributes zero. Thus $\int J(\lambda)d\lambda$ equals that surface integral by Fourier inversion.

Now $M^2t_0\asymp M^{.9}$. Replacing $\widehat\phi(\lambda/(M^2L))$ by $\widehat\phi(0)$ costs $O(M^{-2})$ in the $\lambda$ integral because $\int|\lambda J(\lambda)|\,d\lambda<\infty$. Extending to the full line costs $O(M^{-.9(d-1)})$. The central portion of $S$ therefore equals

$$
\frac{M^{2d-2}}L\left(\widehat\phi(0)
 \int_{Q_y=0}\frac{F}{|\nabla Q_y|}\,dS+O(M^{-2})\right).
$$

The reciprocal factors from $\widehat\phi(0)=x_d^{-1}\int\psi$ and $\nabla Q_y=x_d^{-1}\nabla Q$ cancel.

On $t_0<|t|\le U$ subtract $a$ and integrate by parts using (6). The endpoint bounds and total variation of $\widehat\phi(\pm t/L)$ are bounded independently of $L$. Thus the centered integral before multiplication by $M^d/L$ is $O(M^{d-2-1/5})$. For $|t|>U$, use $|\Theta(t)|\ll M^d$ and $U/L\gg_d M^{1/10}$, giving arbitrary power decay by the Schwartz tail. Restoring the constant $a$ on the whole line contributes $M^d a\phi(0)$, with the central overlap bounded by $O(M^d t_0/L)$.

Finally each sign graph has weighted sum $M^d\int F(u,\sigma u)\,du+O_F(M^{d-1})$ by the Riemann sum estimate. Graph overlaps require a coordinate zero and have total absolute weight $O_F(M^{d-1})$ by rapid decay. This gives the asserted sign term, since $\phi(0)=\psi(0)$. All errors fit the stated bound throughout the range of $L$. $\square$

## Appendix A. Lebesgue measure proof of the two time estimates in Lean

Here is a second route to (2)–(5). It works directly with Lebesgue measure on $(0,A]^{d-1}$, for any fixed $A>0$. One can enlarge $A$ to cover the required box. Endpoint faces have zero volume. The quantitative conclusions for the marked cells use only this measure. The proof of (3) below avoids introducing a smooth density.

In the Lean files let $n=d-2$. Put $B=C_\delta N^{3\delta}(1+\log N)$ with a sufficiently large constant. The file **PeriodicEstimates** bounds both the mean square of each test and the square of its weighted Fourier sum by $B$. In the lattice argument the event is the strict superlevel set. The proof estimates the increments in the integrals of capped powers between successive dyadic caps. A half-period phase shift bounds a nonzero Fourier coefficient by $\mathrm{Lip}(f)/(4|j|)$. With the uniform Lipschitz bound $O(N^4)$, a split at $\lceil N^8\rceil$ suffices. Since $1+\log N\le(1+1/\delta)N^\delta$, we have $B^d\ll_d N^{1/250}$.

Let $I=[a,b]$, $T=b-a>0$, and $G(y)=\int_I e(yt)g(t)\,dt$ for continuous complex $g$. Bessel's inequality applied on $I$ to the modulated function gives

$$
\sum_{j=0}^{K-1}|G(y+j/T)|^2\le T\int_I |g|^2.
$$

Integrate $y$ over any interval of length $1/T$. The adjacent translates cover an interval of length $K/T$, so the integral of $|G|^2$ on every bounded interval is at most $\int_I|g|^2$. In particular, for $j\ne0$,

$$
\int_0^A |G(jr)|^2\,dr\le |j|^{-1}\int_I |g|^2.
$$

For a periodic Lipschitz function $f$ with coefficients $c_j$, Parseval applied to $f(\cdot+h)-f$ bounds $\sum j^2|c_j|^2$ on every finite set by a common constant. Choose $h>0$ with $|jh|\le 1/2$ on that set and use $|e(jh)-1|\ge4|jh|$. Thus $\sum |c_j|<\infty$ by Cauchy–Schwarz. The Fourier expansion holds pointwise. Applying weighted Cauchy–Schwarz to the finite sums of $c_jG(jr)$ and passing to the limit by dominated convergence proves **oneRatio**

$$
\int_0^A\left|\int_I(f(tr)-c_0)g(t)\,dt\right|^2dr
 \le\left(\sum_{j\ne0}\frac{|c_j|}{\sqrt{|j|}}\right)^2\int_I |g|^2 .
$$

In the induction for $a\ge1$ take $g$ to be the remaining product. Each other variable ratio costs at most $(A+1)B$ in squared norm and the last factor costs $(T+1)B$ on $I$. Removing one factor leaves its mean times the deviation for the remaining product. The case with no ratios reduces to an interval shorter than one after removing complete periods. For $T\le1$ apply Cauchy–Schwarz directly in time. Together these estimates give the variance bound $6TB(8(A+1)B)^{d-1}$ in **CubeVariance**.

For $0<a\le1$, write $J(a,b)=\int_{(0,A]^{d-1}}\int_a^b|P|$. On $[a,b]$ with $b\le2a$ use $(A+1/a)B$ for each ratio, then Cauchy–Schwarz in time and space. This gives $J(a,b)^2\le2[A(A+1)]^{d-1}B^d a^{-n}$. Splitting at $2a$ and applying $(x+y)^2\le2x^2+2y^2$ proves the same bound with constant 8 for $J(a,1)^2$ since $2^{-n}\le1/4$. The file **TwoRanges** combines these results with the binary tree estimate for all mesh prefixes, including both endpoints.

**TestCodes** allows mixed products with independent reversals. Their number is at most $20^d N^{3/500}$. At level $E/2$ each individual exceptional set has volume $O_{d,A}(N^{-3/5})$, using a bound $O_d(N^{1/4})$ on the number of tree levels. The union therefore satisfies (4). **DyadicTail** gives the bound with the integer factor $2^{\lfloor\ell/2\rfloor}$ needed by the rank calculation. **CellSize** uses disjoint cells open on the left and closed on the right to count volume. For pointwise selection the floor still selects the lower corner, including points on a face. Both distance bounds hold separately. **GridStability** bounds the resulting score change by one for all large scales.

**AllEndpoints** derives (5) for every coded product and all real endpoints using an accurate rational evaluator, a list enumerating the marks and a decoder reading its entries by rank. **Enumeration** discharges the list specification in **enumeratedEndpoints**. For $m=N^{4n-1}$, the cutoff $\lceil E\rceil$ equals $1+\lfloor\sqrt{\lfloor\sqrt{m-1}\rfloor}\rfloor$. Indeed the fourth power of the integer fourth root of $m-1$ is strictly below $m$, and the fourth power of its successor is at least $m$. The routine compares rational values to this integer, filters the finite grid and sorts by coordinate lists in lexicographic order. Its correctness is independent of the evaluator's accuracy.

## Appendix B. Exact rational algorithm and escape estimate

The formal definition also allows $A=0$, in which case the list is empty. Compute the two scores of Section 4 with $N=2^\ell$ at $p/2^{B\ell}$, using the following finite rules. In particular, all comparisons of scores at the threshold are exact.

* Set $N=2^\ell$, $h=2^{-B\ell}$ and $d_0=1000d$. Use the mixed family of **TestCodes**. Its frequency limit is the integer $d_0$th root rounded down of $N^3$. The radius is one plus the integer $d_0$th root rounded down of $N^{d_0+1}-1$. The routine **binaryRoot** determines the digits from most to least significant by testing integer powers.
* At a rational argument take the maximum of the squared inverse lengths in Section 2 by comparing rationals, with nearest integer given by rounding down after adding $1/2$. For maximum $Z$ return the real component $h\lfloor (Z^{d_0+1}/h^{2d_0})^{1/(2d_0)}\rfloor$ with zero imaginary component. Rounding down the radicand to an integer before extracting the integer root leaves this value unchanged. **HeightRoutine** bounds the absolute error by $h$.
* For the polynomial test use rational pairs with ordinary complex addition and multiplication. Set $m=136(2R+1)^2/h$. Replace $\pi$ by $P_m=(4/m)\sum_{i=0}^{m-1}(1+(i/m)^2)^{-1}$. For each phase argument $s$ take $u=2P_m\{s\}/m$ and use $(1-u^2+iu)^m$. The integrand for $P_m$ has Lipschitz constant at most one before the multiplier 4. Thus $0\le P_m\le4$ and $|P_m-\pi|\le4/m$. For $|u|\le1$ the complex base has norm at most one and differs from $e^{iu}$ by at most $2u^2$. Telescoping the power costs at most $128/m$. The constant approximation costs at most $8/m$ more. Summing the errors and dividing by $N$ gives absolute error at most $h$ in the test. The reversal simply negates the argument.
* Use left sums with step $h$ for the early integral, all long prefixes and every one-period mean. For the latter two calculations perform the complex sums, products and centering before taking the norm. For the early integral take the norm at each sample first. For a rational pair $(a,b)$ evaluate the norm as $h\lfloor\sqrt{(a^2+b^2)/h^2}\rfloor$. Maximize the resulting rational scores.

For the uniform error check at the scales $k=B\ell$ used in Section 4, take $A\ge 2$ and write $M_0=26N^2$, $L_0=(2+200\pi)N^4$ and $U_0=3N^{n+1}$. Each exact and sampled factor has norm at most $M_0$. Within a single step the factor error is bounded by $L_0Ah+h$. The product error is bounded by $R_0=dM_0^{d-1}(L_0Ah+h)$. The same bound works for the product of means by the one-period rule. The early integral has error at most $(R_0+h)U_0$, and every long prefix has error at most $2R_0U_0+h$. Since $3(R_0+h)U_0\le1$ eventually, **scoresAccurate** gives error at most one on the whole grid. The enormous bit sizes make actual enumeration impractical.

**ArithmeticRanks** reads positions in this particular list directly by their binary ranks. **arithmeticIff** identifies the resulting exclusion with (G). **arithmeticFull** proves full Lebesgue measure by taking the countable intersection over $A$. By the established packing and rank bounds, at scales $k=B\ell$ the truncation eventually loses no marks. Thus **rankEndpoints** proves (5) under (G) with no additional accuracy, rank-access or timing premise.

**rectangularEscape** applies this result to the companion problem. In the paper $b=x_d$. The code places $b$ first, and the vector of the first $d-1$ coefficients is called $x$ in Lean. The input to (G) is $(x_i/b)_i$. **actualShortest** identifies the inverse shortest row length of each physical factor with the normalized maximum at scale $M/\sqrt{x_i}$ and argument $x_i\xi$. The comparison factor with the scale $N$ is at most $2/\sqrt{x_i}+\sqrt{x_i}$. **escapeIntegral** integrates the actual product raised to $1+\delta$ on the two-sided set with strict lower and weak upper cutoff. Evenness, the first moment and the time change $t=b\xi$ give, for all sufficiently large real $M$ and all $1\le L\le M^{d-2+1/20}$,

$$
  L^{-1}\int_{M^{-21/20}<|\xi|\le L}\alpha_d^{1+\delta}\,d\xi
  \le C_x(1+M^{d-2-1/5}/L).
$$

**escapeForRatios** also proves this for almost every positive ratio vector, simultaneously for every $b>0$. These statements address the companion estimate.

## Appendix C. Counting formula in Lean

This appendix uses (G) throughout. Set $n=d-2$, $b=x_d$, $y=(1,x_1/b,\ldots,x_{d-1}/b)$ and $\phi(s)=\psi(bs)$. In the code each coordinate stores a pair of real or integer entries. The distinguished coordinate is placed first. Relabel the arguments of $F$ the same way. Write $J(s)=\int F(z)e(sQ_y(z))\,dz$ and $D(F)=\sum_\sigma\int F(u,\sigma u)\,du$. In [physicalCount](PhysicalCount.lean) all positive coefficients, both Schwartz weights, and all sufficiently large real $M$ are quantified. For each such $M$ there is a common $a>0$ with $M^{9/10}/2\le M^2a$ and $a\le M^{-21/20}$ such that simultaneously for every real $1\le L\le M^n$,

$$
\left| S - \psi(0) M^d D(F)
 - \frac{M^{d+n}}{L} \int_{-M^2a}^{M^2a}
       \widehat\phi(s/(M^2 L))J(s)\,ds \right|
 \le C \frac{M^d}{L}M^{n-1/5}.
$$

The theorem requires only the positive coefficients, dimension bound and (G). The finite cutoff in the displayed main term matters. This is an intermediate result.

### From finite tests to the real line

[schwartzPrimitive](SchwartzPrimitive.lean) proves (6). The Lean argument replaces the smooth cutoff by sharp truncation. Extend the clipped array by zero on the lattice. In the supremum norm the difference from the full array is smaller than any prescribed negative power of $N$. Applying $k$ forward differences costs at most $2^k$ on this error. For the full array use $k$ applications of the mean value estimate, giving $O(M^{-k})$. Translation of the finite-support sum implements multiplication by the corresponding power of the character difference. The high-frequency bound follows on choosing $k$ large enough to absorb the grid size, enlarged support, and integration time. The low modes use exact discrete inversion, the factorized diagonal and simultaneous control of the primitives. A summable product majorant controls the omitted infinite tails.

[countCentered](CenteredCount.lean) uses Fourier inversion on the line and absolute integrability to exchange the lattice sum and integral. On both intermediate intervals [primitiveWeight](PartialIntegration.lean) bounds the weighted integral by the primitive bound times a uniform bound on the endpoint and total variation. Beyond the upper cutoff we pay for the crude polynomial sample bound with a finite Schwartz moment. The short central overlap with the subtracted diagonal is controlled by counting zero modes inside the grid and estimating the outside by rapid decay. These steps yield [countReduction](CountReduction.lean).

### Quadrature and sign graphs

[quadrature](Quadrature.lean) gives a direct alternative to the Poisson argument. For a unit-volume tiling, average the translated samples over a tile to obtain the integral. The discrepancy is bounded by the supremum of the sums of first differences over tile shifts. The integral of a difference vanishes, so this bound can be iterated using independent shifts. For the rescaled function $F(z)e(sQ_y(z))$ each difference costs at most a constant times $(1+|s|)/M$ in a rapidly decreasing envelope. Differentiating the phase introduces a linear form, which preserves Schwartz decay of the amplitude. The lattice sum of the envelope is bounded by comparison with its integrals over translated tiles. This gives [centralTheta](CentralTheta.lean) with an arbitrary negative power error on $|t|\le M^{-21/20}$.

[signAsymptotic](SignAsymptotic.lean) assigns the positive sign to a zero entry. This partitions the diagonal exactly. Dropping this convention costs at most the sum over all coordinate slices with a zero, bounded by $O(M^{d-1})$ with the lower-dimensional envelope. Apply the first-order quadrature bound on each complete graph. This proves the stated $D(F)$ contribution with the required accuracy.

### Oscillatory decay and cutoff removal

[oscillatoryDecay](OscillatoryDecay.lean) proves $|J(s)|^2 |s|^{2d}\le C$ for every nonzero $s$. For $H=F e(sQ_y)$, write the squared modulus as the integral in $v$ of $\int \overline{H(x)} H(x+v)\,dx$. Let $R(v)=\sum y_i(v_{i,1}^2+v_{i,2}^2)$. Translating $x$ by $(v_{i,1},-v_{i,2})_i/(4sR(v))$ flips the phase of this correlation. Each application replaces the amplitude by a difference and divides by $-2$. Uniform integrable bounds on the differenced amplitudes give arbitrary inverse powers of $|s|\|v\|$ when the shift is small. In the remaining region use absolute integration. Integrating the resulting envelope at $sv$ gives the bound.

By [oscillatoryMoments](OscillatoryMoments.lean), both $J$ and $sJ$ are absolutely integrable. In the interval $|s|\le M^2a$, the difference between $\widehat\phi(s/(M^2L))$ and $\widehat\phi(0)$ is $O_\phi(|s|/M^2)$. Outside it, $1\le 2|s|/M^{9/10}$. These estimates imply a total replacement error $O(M^{-1/5})$ after integration against $J$ and before multiplication by $M^{2d-2}/L$. For the physical coefficients $x$ the continuous oscillatory integral is $J(bs)$, so its integral over $s$ is $b^{-1}\int J$. This accounts for the factor $b^{-1}$ in $\widehat\phi(0)$. See [completeVolume](CompleteVolume.lean), [physicalMass](PhysicalMass.lean) and [infiniteExpansion](InfiniteExpansion.lean).

### Euclidean surface measure and the vertex

Here take any positive coefficient vector $y$ and write $Q_y$ for its form. Choose a Schwartz function $\rho$ on the line with integral one, by inverse Fourier transformation of a smooth bump equal to one at zero. For $T>0$ Fourier inversion and Fubini give

$$
\int F(X)T\rho(TQ_y(X))\,dX
=\int\widehat\rho(s/T)J(s)\,ds\ \longrightarrow\ \int J(s)\,ds .
$$

Boundedness of $\widehat\rho$ and integrability of $J$ justify the limit. The [tube argument](TubeLimit.lean) also has a direct computation in graph coordinates.

Rotate the first two coordinate pairs by writing the original pairs as $((u+v)/\sqrt2,(v-u)/\sqrt2)$ and $((w+t)/\sqrt2,(t-w)/\sqrt2)$, interchanging their roles if the second absolute difference is larger. The first patch includes ties. The transformations preserve volume. Write $z=(u,t,X',w)$ where $X'$ is the tail. The form becomes

$$
Q_y=c v+2 y_{\rm other}wt+Q_{\rm tail}(X'),\qquad c=2y_{\rm pivot}u .
$$

For $u\ne0$ there is a unique root $v_*(z)$. Write $\Phi(z)$ for the original coordinates at that root. Substitution $s=Tc(v-v_*)$ gives a fiber limit $F(\Phi(z))/|c|$ by continuity and dominated convergence. Uniformly in $T$, the absolute integral in $v$ is bounded on the wedge by

$$
C_m\|\rho\|_1(1+\|(u,t,X')\|)^{-m}\,|u|^{-1}.
$$

Indeed the orthogonal coordinates bound $\|(u,t,X')\|$ by a constant times the norm of the original point. The available $w$ interval has length $2|u|$, so the bound is integrable for sufficiently large $m$. The base hyperplane $u=0$ has Lebesgue measure zero. Thus the two integrals of the fiber limits sum to $\int J$. See [sheetLimit](SheetLimit.lean) and [coneIntegral](ConeIntegral.lean).

Each graph is one-to-one and the two images cover the cone disjointly except where both differences vanish. The latter set is contained in a linear subspace of dimension $2d-2$, hence has zero $(2d-1)$-dimensional Hausdorff measure. It includes the vertex. On the graphs the derivative Gram matrix is $I+\nabla v_*(\nabla v_*)^\top$ in the orthonormal frame. Its determinant is $1+|\nabla v_*|^2$. Differentiating the root identity yields
$|\nabla Q_y(\Phi(z))|=|c|\sqrt{\det((D\Phi)^\top D\Phi)}$.
Consequently the Euclidean surface integral of $F/|\nabla Q_y|$ equals the sum of the fiber integrals and is absolutely convergent.

In Lean [coneSurface](SurfaceMeasure.lean) uses the chart definition of hypersurface measure, summing the pushforwards of the area elements on the disjoint domains. [surfaceElement](SurfaceMetric.lean) verifies the weight against the Gram matrix of the actual derivatives using the Euclidean coordinate dot product. [coneGeometry](SurfaceSupport.lean) certifies coverage, injectivity, the exceptional null set, regularity and support. [densityIdentity](AreaIntegral.lean) proves the integral identity. The development uses the Euclidean area formula as the definition of $dS$. It does not need a comparison of two normalizations of abstract Hausdorff measure.

### Conclusions

[pc2091](PC2091.lean) combines the exact uniform bound with [rowMinimum](BoxOrbit.lean) and the two-sided escape estimate. For $L=M^{d-2}$ the two prefactors coincide. [criticalLittle](CriticalConstant.lean) proves the error divided by $M^d$ tends to zero with the displayed leading constant, also when the leading terms cancel.

Finally [arithmeticFull](RationalCondition.lean) gives (G) almost everywhere. For $x_i=r_i b$ with $b>0$, the ratios in [pc2091](PC2091.lean) reduce to $r_i$. Applying the conditional theorem therefore yields [pc2091AlmostEverywhere](PC2091.lean) with no list hypothesis on the input. [arithmeticDimension](ArithmeticDimension.lean) bounds the dimension of the full complement of (G), hence also of its positive part. The corollary [pc2091Metric](../Metric.lean) takes the positive part of that complement as the common exceptional set. It combines the null measure, explicit dimension bound and both estimates in one statement.
