# Explicit badly approximable ratios for critical-scale counting and escape of mass

## 1. Result and scope

Fix $d\ge4$, $D=d-1$, $n=d-2$. For each infinite binary sequence $\omega$ we specify a vector $r(\omega)\in[1,3]^D$ by a recursion on integers and rationals. It is injective in $\omega$. In particular the all-zero sequence defines one specific vector for each dimension. No search over infinite paths or assumption about typical inputs enters the definition.

**Theorem.** Every vector produced below satisfies (G) of [the counting proof](Proof.md). For every integer $q\ge1$, $p\in\mathbb Z^D$ and each $i$ it also satisfies

$$
\left|r_i-\frac{p_i}{q}\right|\ge\frac{1}{16 R q^2},
\qquad
\left\|r-\frac p q\right\|_\infty
\ge\frac{1}{32 R\, [2(D+1)q]^{1+1/D}} .
$$

The second inequality is simultaneous bad approximability. For the terminology see [Broderick, Fishman, Kleinbock, Reich and Weiss, (1.3)](https://arxiv.org/pdf/1106.1621#page=1). The proof below is elementary and uses no winning-set theorem. The individual bounds concern the $D$ base ratios $x_i/x_d$.

For **every** $b>0$ take $x=b(r,1)$. Both conclusions of [Section 1 of the counting proof](Proof.md#quantitative-almost-everywhere-theorem) hold for these coefficients, with no further exceptional sequence. In particular the full signed lattice count has the two stated main terms and error $O_{x,F,\psi}(M^{2d-2-1/5}/L)$ for every real $1\le L\le M^{d-2}$, including $O_{x,F,\psi}(M^{d-1/5})$ at mean spacing. The two-sided height moment divided by $L$ is $O_x(1+M^{d-2-1/5}/L)$ up to $L=M^{d-2+1/20}$ for exponent $1+1/(1000d)$ and lower cutoff $M^{-21/20}$.

[PCBoxes.family, PCBoxes.answer and PCBoxes.oneExample](BoxFamily/Criterion.lean) are the formal statements. The proof of these examples uses the deterministic implication [BoxCount.pc2091](PC2091.lean). The null-set theorem alone cannot certify one particular sequence.

**Logical scope.** The construction uses the computable numerator lists of (G) as finite input. It supplies an explicit subclass of the badly approximable vectors satisfying (G). Neither of the displayed bad-approximation bounds by itself is asserted to imply (G). No particular algebraic vector is certified. The recursion is finite per prefix and computationally impractical. These distinctions matter for the [reviewer's request](https://github.com/OpenRSI-Foundation/physics-commons/issues/11521#issuecomment-8165455972).

## 2. Constants and finite sets

Put $B_0=1000(D+1)$ and define

$$
w=10(D+1)B_0,\quad R=2^w,\quad H=2((D+1)w+4),\quad
T=2^{(w-8)D},\quad J=2^{w-7}.
$$

At level $s$ let $\rho_s=R^{-s}$ and $K_s=2^{10 B_0 s}$, so $K_s^{D+1}=R^s$. Use the [exact lists](Proof.md#appendix-b-exact-rational-algorithm-and-escape-estimate) $\mathcal P_{n,A,k}$, with empty list for $A=0$. Define a finite **set** of rational centers, removing duplicates,

$$
W_t=\bigcup_{wt\le k<w(t+1)}\ \bigcup_{0\le A\le t}
     \{2^{-k}p:p\in\mathcal P_{n,A,k}\}.
$$

For $t\ge H$ we have $2^t |W_t|\le T^t$. Indeed, each list has length at most $2^{\lfloor (D-1/B_0)k\rfloor}$, so

$$
2^t|W_t|\le 2^{t+w+t+Dw(t+1)-10(D+1)t}\le 2^{(w-8)Dt}.
$$

Here $w\le 2^w$, $t+1\le2^t$ and $(D+1)w\le t$. Also $4HT\le2^H$ since $H=2e$ with $e=(D+1)w+4$ and $8T\le 2^e$, $e\le2^e$. See [Budget](BoxFamily/Budget.lean). Only the list size is used to keep the recursion going.

For a candidate center $x$, compute

$$
P_s(x)=T^s\sum_{\max(H,s)\le t<H(s+1)}
 T^{-t}\#\{y\in W_t:\|x-y\|_\infty\le2\rho_s\}.
$$

This definition looks ahead only finitely many levels. In particular $P_0=0$.

## 3. Recursion

Start at $x^{(0)}=(2,\ldots,2)$. Given $x=x^{(s)}$ with $P_s(x)<1$, write $\rho=\rho_s$, $K=K_s$.

1. In coordinate $i$, try $u_i=x_i-\rho/2$ first, then $x_i+\rho/2$. Take the first choice at distance at least $\rho/2$ from every $p/q$ with $4q^2\le R^s$ and $q\ge1$.
2. Try sign vectors in lexicographic order, negative before positive. Use the first $v=u+\varepsilon\rho/8$ with $\|v-p/q\|_\infty\ge\rho/8$ for every integer vector $p$ and $1\le q$ with $2(D+1)q\le K^D$.
3. In the grid $a\in\{0,\ldots,J-1\}^D$ retain precisely those $a$ for which $P_{s+1}(v+8\rho_{s+1}a)<1$. Use the lexicographically first retained digit if $\omega_s=0$ and the last if $\omega_s=1$. Set $x^{(s+1)}=v+8\rho_{s+1}a$.

Every comparison is rational. For a proposed point and a fixed denominator it suffices to check nearest integers coordinatewise, including ties. [clearFinite and freeFinite](BoxFamily/Criterion.lean) prove that these finite checks are equivalent to the full rational exclusions. The lists are defined by bounded calculations before applying them to the candidate. Thus the first $s$ bits determine $x^{(s)}$ by a terminating, albeit very large, arithmetic computation. Every computable bit stream, in particular the all-zero stream, yields a computable real vector by the error bound below. No computability assertion is made for an arbitrary infinite bit stream. The Lean files use real embeddings and classical finite-set selection to express the construction. They do not provide an efficient executable implementation.

The closed cubes of radius $\rho_s$ about the successive centers are nested. Indeed $8J/R=1/16$, so the displacement is at most $(1/2+1/8+1/16)\rho_s$, and $\rho_{s+1}\le\rho_s/128$. The unique common point is $r(\omega)$. Each prefix gives a certified error at most $\rho_s$.

### A sufficient condition in terms of finite sets of numerators

Let $C_s$ consist of the $2^s$ integer vectors $R^s x^{(s)}(e)$ obtained from the words $e\in\{0,1\}^s$. These are integers since $8\mid R$ and the shifts in step 3 are integral multiples of $\rho_{s+1}$. For the given positive ratios $r=(x_i/x_d)_{i<d}$ impose the following condition.

$$
 \forall s\ge0\quad\exists p\in C_s\quad\|R^s r-p\|_\infty\le1. \tag{F}
$$

Each level uses only a finite union of closed rational cubes. It requires no input bit stream, asymptotic count, or integral involving the ratios under test. The construction of $C_s$ uses the finite lists in Section 2. The argument in Section 6 deduces (G) directly from (F), with a uniform threshold. See [levelTest, allLevels, effective and directTest](BoxFamily/Criterion.lean), where the same inequalities are divided by $R^s$. Extending a finite word by zeros has no effect on its center, by [common](BoxFamily/Addresses.lean).

For completeness, the levelwise formulation and the single-stream formulation in [rationalTest](BoxFamily/Criterion.lean) give exactly the same family. At the first differing bit, two children have disjoint closed cubes by Section 5. All descendants stay in their respective cubes. Thus there is at most one admissible word at each level for a given $r$. By nesting, the words given by (F) must be compatible and define one stream. Conversely, the limit for any stream is in its cube at every level. The [integerCenters](BoxFamily/Addresses.lean) and [identify](BoxFamily/Criterion.lean) lemmas give the integer representation and uniqueness of the limit for fixed bits.

**First prefix.** At $s=0$ the denominator ranges in steps 1 and 2 are empty. Thus $u_i=3/2$ and $v_i=11/8$. At level 1 the first group of forbidden levels contributes zero and the new group costs at most $1/4$ by Section 5. Every digit is available. Consequently the all-zero example has $|r_i-11/8|\le R^{-1}$ for all $i$. This deduction uses the score bound and does not require executing the full list generator.

## 4. The two rational exclusions are possible

For step 1, failure on both sides would give two distinct fractions on opposite sides of $x_i$, less than $2\rho$ apart. Their separation is at least the reciprocal of the product of their denominators, hence at least $4\rho$.

For step 2, consider the fractional parts of $j\cdot u$ for $j\in\{0,\ldots,K\}^D$. Two fall in one of $K^D$ equal half-open intervals. Subtract in a suitable order. There are a nonzero integer vector $m$ and integer $h$ with $\|m\|_\infty\le K$ and

$$
0\le m\cdot u-h\le K^{-D}.
$$

Every rational vector $y=p/q$ in the cube of radius $\rho$ about $u$ with $2(D+1)q\le K^D$ satisfies $m\cdot y=h$. Indeed

$$
 |m\cdot y-h|\le DK\rho+K^{-D}=(D+1)K^{-D}\le(2q)^{-1}.
$$

The left side is an integer multiple of $1/q$. Choose the signs of $m$, with either sign at zeros. If $y$ is strictly within $\rho/8$ of the resulting $v$ in sup norm, then $m\cdot(y-u)>0$, which precludes equality. This proves existence for the lexicographic search. See [Normals](BoxFamily/Normals.lean) and [Sides](BoxFamily/Sides.lean).

## 5. The list exclusions leave at least two digits at each step

There are $J^D=2^D T\ge 2T$ candidates. The cubes of radius $2\rho_{s+1}$ about them are pairwise disjoint by the spacing $8\rho_{s+1}$ and lie inside the cube of radius $2\rho_s$ about $x$. Consequently, if the child scores are restricted to $t<H(s+1)$, their sum is at most $T P_s(x)<T$. This counts every old point at most once at each level. See [BaseGeometry](BoxFamily/BaseGeometry.lean) and [Shadows](BoxFamily/Shadows.lean).

For a single child the newly included $H$ levels contribute at most

$$
H T^{s+1}2^{-H(s+1)}\le 1/4
$$

by Section 2. A rejected child therefore costs at least $3/4$ in the old sum. If at most one survived, this sum would be at least $3(2T-1)/4\ge T$ since $T\ge2$. This proves that both choices always exist and differ. The first differing bit separates two limit points since their child cubes are disjoint. See [NextStep](BoxFamily/NextStep.lean), [Explicit](BoxFamily/Explicit.lean) and [distinct](BoxFamily/Addresses.lean).

## 6. Consequences for the resulting ratios

**Condition (G).** Fix any $A$. For every $k\ge w\max(H,A)$ set $t=\lfloor k/w\rfloor\ge\max(A,H)$. Choose any level-$t$ center $x^{(t)}$ allowed by (F). Its score is strictly less than one by construction. If $p\in\mathcal P_{n,A,k}$ satisfied $\|2^{-k}p-r\|_\infty<2^{-k}$, then $y=2^{-k}p\in W_t$ and

$$
\|y-x^{(t)}\|_\infty\le 2^{-k}+\rho_t\le2\rho_t .
$$

The $t$-th term alone would contribute at least one to $P_t(x^{(t)})$, a contradiction. This proves (G) with all box bounds and scales, including scales outside the subsequence used for analytic transfer.

**Individual bad approximability.** During the step at level $s$, the final vector lies within $(1/8+1/16+1/R)\rho_s\le\rho_s/4$ of $u$. Given $q$, choose $s\ge1$ with $R^{s-1}\le4q^2<R^s$. Step 1 gives distance at least $\rho_s/4\ge 1/(16Rq^2)$ from each $p_i/q$. See [Limits](BoxFamily/Limits.lean).

**Simultaneous bad approximability.** For $q\ge1$ choose $s\ge1$ with $K_{s-1}^D\le2(D+1)q<K_s^D$. The final vector lies within $(1/16+1/R)\rho_s$ of $v$. Step 2 therefore gives distance at least $\rho_s/32$ from each $p/q$. Since $R^{s-1}=K_{s-1}^{D+1}$ this yields the second bound in Section 1. [Together](BoxFamily/Together.lean) writes it without fractional powers, as the equivalent inequality

$$
1\le (32R\|r-p/q\|_\infty)^D [2(D+1)q]^{D+1}.
$$

Finally $r_i\ge1$, and $(r_i b)/b=r_i$ for $b>0$. The deterministic [counting and escape theorem](PC2091.lean) now applies with exactly the required coefficients. The argument proves both estimates for every path and the full-measure statement of the earlier manuscript remains valid separately.
