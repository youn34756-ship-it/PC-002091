# Critical windows for rectangular boxes via rational approximation with bounded descriptions

## 1. Statement

Use the form $Q$ of [PC-2091](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2091). Thus $Q(u,v)=\sum_{j=1}^d x_j(u_j^2-v_j^2)$, with $x_j>0$. Put $D=d-1$, $r=(x_j/x_d)_{j<d}$ and $y=(r,1)$. The following is a sufficient Diophantine condition. It restricts which simultaneous rational approximants must be avoided by the description lengths of their integer data. It uses neither a spectral statistic nor a lattice height.

Fix $\delta=1/(1000d)$. At each integer $k\ge1$ make a finite list of rational vectors as follows.

* Allow every binary description of length at most $\lfloor(D-\delta)k\rfloor$. Interpret it as a self-delimiting machine code followed by arbitrary input bits. Run that deterministic machine with these bits and $k$ in binary on separate input tapes for at most $2^{k^2}$ steps.
* Retain outputs consisting of signed binary integers $(p_1,\ldots,p_D,q)$ with $2^k\le q<2^{k+1}$, represented by the point $p/q$. Reduction of fractions is unnecessary.

Any fixed standard effective coding works. For definiteness use deterministic multitape Turing machines, a finite binary table specifying the tape count, states, alphabet, initial and halting states and transitions in lexicographic order, natural numbers coded as unary bit-length followed by the ordinary binary digits, then raw input after the table. Invalid codes are ignored. Use a sign bit and the same integer magnitude code on output. Only the existence of a constant-length header for each fixed algorithm and the count of bit strings matter.

**Condition (R).** For all sufficiently large $k$, every retained point satisfies

$$
\max_{j<d}|r_j-p_j/q|\ \ge\ 1/q.
$$

This is a restricted-denominator-and-numerator approximation condition, stronger than ordinary finite Diophantine type. It imposes finitely specified rational inequalities at each scale. The computational cutoff makes the list decidable. Testing large scales is exceedingly expensive.

**Theorem.** For every $d\ge4$ and every $r$ satisfying (R), for arbitrary fixed Schwartz weights on $\mathbb R^{2d}$ and $\mathbb R$, uniformly for real $1\le L\le M^{d-2}$,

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

with $\beta=1+\delta$, $\eta=1/20$. In particular the count error at mean spacing is $O(M^{d-1/5})$.

### Scope of the hypothesis

At scale $k$ the open forbidden cubes number at most $2^{1+(D-\delta)k}$ and have side at most $2^{1-k}$. The limsup therefore has Hausdorff dimension at most $D-\delta$ by summing the powers of their diameters. In particular (R) holds on a set of full measure. There are also computable examples in every open positive box. Start with a closed rational cube in the box and choose a starting scale making the sum of the forbidden volumes less than half its volume. In any rational subcube the remaining measure is computable to arbitrary accuracy by finite rational unions and the geometric tail. At every bisection search all children concurrently until one has certified positive remaining measure. Nested closed children converge to a computable point avoiding all the open cubes from the starting scale on.

To see a classical consequence, take two distinct coordinates of $y$. If $|y_i/y_j-a/b|<b^{-4}$ for arbitrarily large positive $b$, take $k=\lfloor 3\log_2 b\rfloor$. Encode $a,b$ in $2\log_2 b+O(\log k)$ bits and all but one of the $D$ variable coordinates to $k+C$ fractional bits for a fixed sufficiently large $C$. Omit the numerator coordinate if variable, otherwise the denominator coordinate. Multiplication or division reconstructs the omitted coordinate to within $2^{-k}/4$ for large $b$, since the ratios are fixed and positive. Rounding all reconstructed values to the $2^{-k}$ grid contradicts (R) with $q=2^k$. Thus each ratio has a lower bound $\gg_y b^{-4}$. The proof below uses the stronger joint restriction. For instance even one algebraic coordinate of $r$ can be reconstructed cheaply by polynomial root isolation in a fixed isolating interval, so such examples are excluded. No implication from ordinary bad approximability to (R) is claimed.

### Context

[Kim, Marklof and Welsh](https://arxiv.org/abs/2601.03209) treat dimension three under classical arithmetic conditions. Their Sections 1 and 3 motivate the two terms, height and small-time split. [Blomer and Li](https://arxiv.org/abs/2211.02469) study correlations for random diagonal forms. Almost-everywhere Poisson statistics have substantial precedent. The point here is the explicit sufficient condition for **both** estimates, with uniform power savings. The argument uses a two-time estimate with one independently averaged ratio, then encodes exceptional rational cells by rank.

## 2. The periodic tests

Write $e(s)=\exp(2\pi i s)$. Work at dyadic $N=2^\ell$, covering every real $N\le M\le 2N$. Set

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
\sum_{n\ne0}\frac{|\widehat h(n)|}{\sqrt{|n|}}\ll W\sqrt{\log N},
\qquad
\|h\|_\infty\ll N^2,\quad {\rm Lip}(h)\ll N^6. \tag{1}
$$

For the exponential polynomials, the zero coefficient is $O(R/N)$. For $n\ne0$, the multiplicity of $u^2-v^2=n$ is at most twice the divisor count of $|n|$ by the factorization $(u-v)(u+v)$. This is $O_\delta(N^\delta)$ for $|n|\le R^2$ by the elementary divisor bound. Indeed for any positive exponent $\epsilon$, $j+1\le p^{\epsilon j}$ for all large primes, and each of the finitely many remaining primes costs a constant. The sum of multiplicities is at most $H^2$. Parseval now gives squared norm $O(N^{3\delta})$. Differentiating the finite sum proves the Lipschitz bound.

For $A_N$, the term $q=0$ supplies $1/N$, and $A_N\le N$. Only $1\le q\le N^2$ and the nearest integers $p$ need be considered besides that term. For $1\le Y\le N$, the event $A_N\ge Y$ requires some $1\le q\le N/Y$ with $\|qs\|_{\mathbb R/\mathbb Z}\le 1/(NY)$. Its measure on a period is at most $2/Y^2$. Layer integration gives

$$
\int_0^1 h_* \ll 1,\qquad \int_0^1 h_*^2\ll_\delta N^{2\delta}.
$$

Each nonconstant candidate for $h_*$ has derivative bounded by $\beta N q (N/q)^{\beta+1}\ll N^4$ by differentiating its length. The maximum has the same Lipschitz bound. Finally Cauchy–Schwarz and Parseval up to $|n|=N^{10}$ give the weighted sum in (1) there. Beyond this point the polynomial tests have no modes, and the height test has coefficients $\ll N^4/|n|$ by integration by parts. This proves (1).

Use all products $P(t,r)=\prod_{j\le d} h_j(t y_j)$ of polynomial tests and the one product with every factor $h_*$. Include their time reversals by replacing $h_j(s)$ by $h_j(-s)$. There are $O_d(N^{6d\delta})$ products. Write $\mu_j=\int_0^1 h_j$ and $m_P=\prod_j\mu_j$. Constants may depend on $d$ and a fixed integer $A\ge2$. In estimates involving $r$, take the product measure with factors $\rho(r_j)\,dr_j$, where $\rho$ is nonnegative, smooth, compactly supported, and at least one on $[0,A+1]$. Denote integration in this finite measure by $\mathbb E$.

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

against $K$. This gives an upper bound $2\|f\|_{L^2(I)}^2/\sqrt{|nm|}$ for each kernel integral. Now $\|f\|_{L^2(I)}^2\ll |I|W^2$. Summing by (1) gives $O(|I|W^{2d}\log N)$ for the squared integral of each term. Cauchy–Schwarz over the $d$ terms proves (3), since $W^{2d}=N^{1/50}$.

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

Partition $[0,A]^D$ into cells of side $h$ using their lower corners $p/2^k$ (use an integer $A>\max r_j$). At each corner compute a rational approximation $\widetilde Z$ of $Z$ within 1. Mark if $\widetilde Z\ge\lceil E\rceil$. These instructions are uniform and use only polynomial time in $N$ for fixed $d,A$, including enumeration of the entire grid. More explicitly,

1. Use left endpoint sums at mesh $h$ for both time intervals, accumulating the long integral and taking prefix maxima. The quadrature error is $O((1+U)N^{6d}h)$. The endpoints are grid points. Use exact mode counts for the polynomial means with the phases evaluated to high precision, and a one-period quadrature at mesh $h$ for the height mean.
2. At a rational argument all phases reduce modulo one by integer arithmetic. Evaluate the exponentials by Taylor sums on a bounded interval, using for instance the alternating arctangent series with the Machin formula for $\pi$. For the height compare rational squared lengths for $q\le N^2$ and nearest $p$, then use bisection with integer powers for the fixed rational exponent. Complex absolute values can also use bisection. All rounding cutoffs in the test indices and threshold are computed by integer powers.
3. For instance approximate the scalar exponentials and height values to absolute error $h^3$, using dyadic rounding, and do the finite sums and products of these approximants exactly with final absolute values accurate to $h^3$. Each polynomial factor loses at most $H^2 h^3$, and each product loses at most $O_d(N^{3d+4}h^3)$ from these evaluations. Height mean quadrature adds $O_d(N^{2d+6}h)$ at the product level. Even after multiplication by $1+U$ all errors tend to zero. These operations have polynomial time cost in $N$, since the number of grid points, times, modes and summands is polynomial for fixed $d,A$, and the required scalar accuracy uses $O_d(\log N)$ fractional bits. Fix any deterministic rounding convention, using absolute-error approximations so exact equality of transcendental numbers is never tested.

Thus every marked cell lies in the set in (4) for large $N$, and every point with $Z>2E$ lies in a marked cell. The number marked is at most

$$
C_{d,A} 2^{Dk} N^{-1/2}=C_{d,A} 2^{(D-1/(2B))k}.
$$

A fixed program for $d,A$ outputs $(p,2^k)$ given the binary rank of a marked corner in lexicographic order, by rerunning the grid computation. It finishes within $2^{k^2}$ steps eventually. Header and rank fit in $\lfloor(D-\delta)k\rfloor$ bits because $1/(2B)>\delta$. Take the half-open cell containing $r$ using coordinatewise floors. Its lower corner lies at distance strictly less than $2^{-k}$. Condition (R) excludes its being marked, at every sufficiently large scale. This argument needs no computable bound on the implicit constant in (4).

Consequently $Z\le2E$. Moving any time endpoint by at most $h$ costs $o(1)$ by the supremum bound. We have proved, for every test,

$$
\int_{t_0}^1 |P|\,dt\ll E,\qquad
\sup_{1\le T\le 1+U}\left|\int_1^T(P-m_P)\,dt\right|\ll E. \tag{5}
$$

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

## Appendix. Lebesgue measure proof of the two time estimates in Lean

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

**TestCodes** even allows mixed products with independent reversals. Their number is at most $20^d N^{3/500}$. At level $E/2$ each individual exceptional set has volume $O_{d,A}(N^{-3/5})$, using a bound $O_d(N^{1/4})$ on the number of tree levels. The union therefore satisfies (4). **DyadicTail** gives the bound with the integer factor $2^{\lfloor\ell/2\rfloor}$ needed by the rank calculation. **CellSize** uses disjoint cells open on the left and closed on the right to count volume. For pointwise selection the floor still selects the lower corner, including points on a face. Both distance bounds hold separately. **GridStability** bounds the resulting score change by one for all large scales.

**AllEndpoints** derives (5) for every coded product and all real endpoints using an accurate rational evaluator, a list enumerating the marks and a decoder reading its entries by rank. **Enumeration** discharges the list specification in **enumeratedEndpoints**. For $m=N^{4n-1}$, the cutoff $\lceil E\rceil$ equals $1+\lfloor\sqrt{\lfloor\sqrt{m-1}\rfloor}\rfloor$. Indeed the fourth power of the integer fourth root of $m-1$ is strictly below $m$, and the fourth power of its successor is at least $m$. The routine compares rational values to this integer, filters the finite grid and sorts by coordinate lists in lexicographic order. Its correctness is independent of the evaluator's accuracy.

## Appendix. An explicit arithmetic alternative and the escape estimate

The formal proof also gives a separate sufficient condition (G) with no reference to a universal machine. It is a restriction on the numerators of simultaneous dyadic approximations. It is tailored to this problem and expensive to test. No claim of equivalence with (R) or with a classical finite-type condition is needed. All lists in (G) are specified by terminating integer and rational operations. In particular, the test on the ratios does not involve an integral, a limit of empirical counts or a real-valued oracle.

Write $n=d-2$, $D=n+1$ and $B=100(n+2)$. For positive integers $A$ and $k$, put $\ell=\lfloor k/B\rfloor$. List the vectors of integers $0\le p_i<A2^k$ in lexicographic order, retaining those for which **scoresQ** at $(n,\ell,p)$ is at least **thresholdInt** at $(n,\ell)$. Retain only the first $2^{\lfloor(D-\delta)k\rfloor}$ survivors, or all of them if fewer survive. Call this list $\mathcal P_{n,A,k}$. To be precise, even away from multiples of $B$, the evaluation argument is $p/2^{B\ell}$. Only multiples of $B$ are used for the pointwise estimates.

**Condition (G).** For each positive integer $A$ and every sufficiently large $k$ depending on $A$, require

$$
  \forall p\in\mathcal P_{n,A,k},\qquad
  \max_i |2^k r_i-p_i|\ \ge 1.
$$

The formal definition also allows $A=0$, for which the list is empty. The following gives the computational details of **scoresQ**. It replaces the implementation choices of Section 4 while keeping the accuracy required there.

* Set $N=2^\ell$, $h=2^{-B\ell}$ and $d_0=1000d$. Use the mixed family of **TestCodes**. Its frequency limit is the integer $d_0$th root rounded down of $N^3$. The radius is one plus the integer $d_0$th root rounded down of $N^{d_0+1}-1$. The routine **binaryRoot** determines the digits from most to least significant by testing integer powers.
* At a rational argument take the maximum of the squared inverse lengths in Section 2 by comparing rationals, with nearest integer given by rounding down after adding $1/2$. For maximum $Z$ return the real component $h\lfloor (Z^{d_0+1}/h^{2d_0})^{1/(2d_0)}\rfloor$ with zero imaginary component. Rounding down the radicand to an integer before extracting the integer root leaves this value unchanged. **HeightRoutine** bounds the absolute error by $h$.
* For the polynomial test use rational pairs with ordinary complex addition and multiplication. Set $m=136(2R+1)^2/h$. Replace $\pi$ by $P_m=(4/m)\sum_{i=0}^{m-1}(1+(i/m)^2)^{-1}$. For each phase argument $s$ take $u=2P_m\{s\}/m$ and use $(1-u^2+iu)^m$. The integrand for $P_m$ has Lipschitz constant at most one before the multiplier 4. Thus $0\le P_m\le4$ and $|P_m-\pi|\le4/m$. For $|u|\le1$ the complex base has norm at most one and differs from $e^{iu}$ by at most $2u^2$. Telescoping the power costs at most $128/m$. The constant approximation costs at most $8/m$ more. Summing the errors and dividing by $N$ gives absolute error at most $h$ in the test. The reversal simply negates the argument.
* Use left sums with step $h$ for the early integral, all long prefixes and every one-period mean. For the latter two calculations perform the complex sums, products and centering before taking the norm. For the early integral take the norm at each sample first. For a rational pair $(a,b)$ evaluate the norm as $h\lfloor\sqrt{(a^2+b^2)/h^2}\rfloor$. Maximize the resulting rational scores.

For a uniform error check write $M_0=26N^2$, $L_0=(2+200\pi)N^4$ and $U_0=3N^{n+1}$. Each exact and sampled factor has norm at most $M_0$. Within a single step the factor error is bounded by $L_0Ah+h$. The product error is bounded by $R_0=dM_0^{d-1}(L_0Ah+h)$. The same bound works for the product of means by the one-period rule. The early integral has error at most $(R_0+h)U_0$, and every long prefix has error at most $2R_0U_0+h$. Since $3(R_0+h)U_0\le1$ eventually, **scoresAccurate** gives error at most one on the whole grid. The enormous bit sizes make actual enumeration impractical.

**ArithmeticRanks** reads positions in this particular list directly by their binary ranks. **arithmeticIff** identifies the resulting exclusion with (G). **arithmeticFull** proves full Lebesgue measure by taking the countable intersection over $A$. By the established packing and rank bounds, at scales $k=B\ell$ the truncation eventually loses no marks. Thus **rankEndpoints** proves (5) under (G) with no additional accuracy, rank-access or timing premise.

**rectangularEscape** applies this result to the companion problem. The last coefficient is $b=x_d$, and the vector of the first $d-1$ coefficients is called $x$ in Lean. The input to (G) is $(x_i/b)_i$. **actualShortest** identifies the inverse shortest row length of each physical factor with the normalized maximum at scale $M/\sqrt{x_i}$ and argument $x_i\xi$. The comparison factor with the scale $N$ is at most $2/\sqrt{x_i}+\sqrt{x_i}$. **escapeIntegral** integrates the actual product raised to $1+\delta$ on the two-sided set with strict lower and weak upper cutoff. Evenness, the first moment and the time change $t=b\xi$ give, for all sufficiently large real $M$ and all $1\le L\le M^{d-2+1/20}$,

$$
  L^{-1}\int_{M^{-21/20}<|\xi|\le L}\alpha_d^{1+\delta}\,d\xi
  \le C_x(1+M^{d-2-1/5}/L).
$$

**escapeForRatios** also proves this for almost every positive ratio vector, simultaneously for every $b>0$. These statements address the companion estimate.

## Appendix: Truncated counting formula in Lean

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

### Oscillatory decay and remaining work

[oscillatoryDecay](OscillatoryDecay.lean) proves $|J(s)|^2 |s|^{2d}\le C$ for every nonzero $s$. For $H=F e(sQ_y)$, write the squared modulus as the integral in $v$ of $\int \overline{H(x)} H(x+v)\,dx$. Let $R(v)=\sum y_i(v_{i,1}^2+v_{i,2}^2)$. Translating $x$ by $(v_{i,1},-v_{i,2})_i/(4sR(v))$ flips the phase of this correlation. Each application replaces the amplitude by a difference and divides by $-2$. Uniform integrable bounds on the differenced amplitudes give arbitrary inverse powers of $|s|\|v\|$ when the shift is small. In the remaining region use absolute integration. Integrating the resulting envelope at $sv$ gives the bound.

The outstanding steps in Lean are to remove the cutoff and replace the Fourier weight by its value at zero with the stated uniform error, then identify $\int J$ with the cone density, including the vertex and the surface normalization. The time-limited decoder of (R) remains separate from (G).
