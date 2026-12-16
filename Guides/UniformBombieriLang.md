# Uniform Bombieri–Lang, one cover and three consequences

The key object is a cover of the points by irreducible sets that admit no nontrivial general-type quotient in the sense below. Once you know this cover, you can multiply equations to prove non-density or show that each piece contains at most one point. The two deductions need different hypotheses.

The [project-04 reading edition](../EntryPoints/project-04/UniformBombieriLang.lean#L37-L59) follows `Statements.UniformBombieriLangProved 4–22`. Eleven definition comparisons are reflexive. The final `w823025.w765667` uses a second reflexive equality with a conjunction of three theorem types. In `P.M99965 4–6` the three proofs are projections of `v566686` in `P.M84170 6–7`. This is a source walkthrough of the Alpöge–Anonymous–Claude release. The checks here concern file hashes and locations. They do not independently verify the mathematical inputs or rebuild Lean.

For a first pass, read [the statement](#what-is-uniform) and then [the short deductions](#the-short-deductions-worth-reading-first). Each deduction starts from the same cover.

| Question | Where the proof answers it |
| --- | --- |
| How does one cover give both non-density and a point count? | Compare [the generic points](#which-generic-point-does-each-argument-use), then follow [the product of equations](#one-polynomial-for-the-whole-cover) and [the one-point argument](#why-each-piece-contributes-at-most-one-point). |
| Where does the cover come from? | Start with [the height estimate](#how-regular-ratios-bound-the-height-of-a-specialization). Follow [the obstruction on a fibre power](#how-the-lattice-model-gives-the-obstruction-on-a-fibre-power) to [a separator for one point](#from-an-obstruction-on-a-fibre-power-to-a-single-point-separator). |
| How does the proof control the field of definition? | Look at [coefficient replacement](#how-coefficient-replacement-bounds-the-relation-degree-from-below), [independent field copies](#why-independent-copies-give-the-universal-relation-inclusion) and [descent to the original field](#descending-the-component-and-image-bounds-to-the-original-field). |
| Why can the same bound work for every input of a given size? | Follow [the recursive cut](#how-the-recursive-cut-controls-both-the-number-and-the-degree), [the component bound](#bounding-irreducible-components-via-universal-equations) and [the final estimate](#the-final-common-ackermann-bound). |

## What is uniform?

Read `Statements.UniformBombieriLang 66–74, 86–100`. Fix an algebraically closed field $k$ of characteristic zero and $N\le\sigma$. Choose a set $t\subseteq k$ algebraically independent over $\mathbb Q$ and put $\Omega=\mathbb Q(t)$. Take an intermediate field $K$ between $\Omega$ and $k$ with module rank at most $\sigma$ over $\Omega$. There is no finite size requirement on $t$.

The affine set $X\subseteq k^N$ is the common zero set of a family of polynomials over $k$ of total degrees at most $\sigma$. The family need not be finite. No coefficient height or field discriminant occurs in the final bound. Write $X(K)$ for the points of $X$ with every coordinate in $K$, even if the chosen equations have coefficients outside $K$. Every clause uses the same bound

$$
B=\operatorname{ack}(23,\sigma+1).
$$

- **Uniform.** If `Dominates e X` holds for some $e$, there is a polynomial over $k$ of degree at most $B$ vanishing on $X(K)$ and nonzero at some point of $X$. The witness $e$ may be arbitrarily large.
- **Lang.** Without the dominance assumption, $X(K)$ is covered by at most $B$ irreducible closed subsets $Z$ of $X$. Each is cut out in the ambient space in degree at most $B$, and none satisfies `Dominates e Z` for any $e$. The cover need only contain $X(K)$.
- **Count.** Suppose for every extension $L/k$ and every $\xi\in L^N$ satisfying every polynomial equation over $k$ that holds throughout $X$, the field $k(\xi)$ is of general type over $k$. Then $|X(K)|\le B$.

There is a crucial difference between the generic points in the first clause and the tuples in the third. For `Dominates e X`, the polynomials vanishing at $\xi$ must be **exactly** those vanishing on $X$. There must be $e$ numerators $a_i$ and one denominator $b$, all of degrees at most $e$, for which $W=k(a_i(\xi)/b(\xi):i<e)$ is of general type and strictly larger than the bottom intermediate field. This last test also rules out $b(\xi)=0$, since Lean's division by zero would give only zeros. For `Count` the implication goes one way. It applies to the generic point of every irreducible piece contained in $X$.

The definitions in `Statements.UniformBombieriLang 19–23, 42–48` explain the geometric language. Irreducibility requires relative closedness, nonemptiness and the test that a product vanishing everywhere forces one factor to vanish everywhere. General type requires a finitely generated field extension with a transcendence basis $z_i$, derivations $D_i$ satisfying $D_i(z_j)=\delta_{ij}$, an integer $m>0$ and $g\ne0$. Each of $g,gz_i$ must be regular in the following sense. In every discrete valuation ring $O$ of the field containing the base, the element must be expressible as $a\det(D_i(u_j))^m$ for $a,u_j\in O$.

## How regular ratios bound the height of a specialization

This step is [P.M29257 8–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29257.lean#L8-L53), with reading module [ExceptionalOrBoundedSpecialization](../Edition/P/UniformPoints/E/ExceptionalOrBoundedSpecialization.lean#L14-L59). The first theorem (`w338592`) uses a monotone function $G$ and the projective level estimate of P.M93700. Its inputs include a tuple $x$ of length $M\le g$ generating a general-type field $K/\mathbb Q$, a selected transcendence basis $x\circ T$ of length $n$, and a size-$g$ algebraic relation for every coordinate. Here the integer polynomial has total degree at most $g$ and the sum of the absolute values of its coefficients is at most $2^g$. The specialized tuple $y$ lies in a number field $F$ with degree and absolute discriminant at most $g$. The kernel inclusion $I(x)\subseteq I(y)$ allows $y$ to satisfy additional equations.

**Regular ratios and the projective site (lines 13–27).** The map $T$ is injective because $x\circ T$ is algebraically independent, so $n\le M\le g$. The hypothesis $2^{2^{g+12}}\le m$ therefore gives $2^{2^{n+12}}\le m$ and $m>0$. The call to `exists_regular_independent_ratios` (P.M68881, original `w229921`) gives derivations $D_i$ dual to the chosen transcendence basis, and nonzero regular elements $f_0,\ldots,f_n$ whose ratios $f_i/f_0$ for $1\le i\le n$ are algebraically independent. The next call (original `w257994`) packages these derivations as a basis of the derivation space, with the same values $D_i$.

The site has projective coordinates $(1,x_0,\ldots,x_{M-1})$, with the selected indices shifted by one. This preserves field generation and the chosen transcendence basis. Put $q=m+g+1$. The original coordinates have algebraic relations of size at most $g\le q$, and the added coordinate $1$ has the relation $X_{\mathrm{none}}-1$ of size one. Thus the entire site satisfies the size-$q$ predicate. In particular, the proof does not suppose that $x$ has bounded arithmetic height.

**The local condition (lines 28–36).** For each valuation appearing in the projective estimate, the proof obtains the discrete-valuation condition from the supplied adapted-basis input, using the residue tuple of length $n-1$ and finite generation of $K$. The auxiliary regularity lemma `exists_unit_coords_regular_quotient` (P.M68881, original `w674872`) then supplies coordinates $u_j$ of valuation one and

$$
J_D(u)=\det\bigl(D_r(u_j)/u_j\bigr)_{1\le r,j\le n}\ne0,
\qquad f_i/J_D(u)^m\in O.
$$

Here $O$ is the valuation subring, with multiplicative valuation. In that lemma, the original regular expression is $f_i=a\det(D_r(v_j))_{1\le r,j\le n}^{\,m}$ with $a,v_j\in O$. A coordinate of valuation strictly less than one is replaced by $1+v_j$. A unit coordinate is unchanged. Derivatives remain unchanged, and all resulting coordinates have valuation one. Hence replacing ordinary by logarithmic derivatives does not change the determinant's valuation. Nonvanishing follows from $f_i\ne0$ and $m>0$. The quotient has the valuation of $a$ and belongs to $O$. Back in P.M29257 the determinant of the site's matrix equals $J_D(u)$ by transpose invariance of the determinant and equality of the two derivation families. With the constant form $1$ and exponent zero, this is precisely the local domination condition used by the projective estimate.

**Specialization and elimination of the counting term (lines 37–45).** Apply the projective level estimate with size parameter $q$, one form $B_0=1$, exponent $e_0=0$, and specialized coordinates $(1,y)$. The nonzero-form condition holds because the constant form evaluates to one. The counting term vanishes. At each place, a witness for the constant equation would have to satisfy an impossible condition at index zero. The finite sum over that empty proposition vanishes.

For an integer polynomial in the extended coordinates, substitute $1$ for its first variable to obtain a polynomial over $\mathbb Q$ in the remaining coordinates. The evaluation identity of P.M68881 (original `w754557`) identifies its evaluation with evaluation of the extended polynomial. The kernel inclusion $I(x)\subseteq I(y)$ then transfers any vanishing relation on $(1,x)$ to $(1,y)$. This proves the specialization condition without requiring equality of the kernels.

**The two branches (lines 46–50).** The exceptional branch yields an integer polynomial relation on $y\circ T$ with size parameter $G(q)$. By monotonicity of $G$ and $g+1\ge1$, this is at most the final parameter $G(q+g)(g+1)$. The nonexceptional branch, after removing the counting term, gives the projective height bound

$$
h(1,y)\le G(q+[F:\mathbb Q])\bigl(1+\log|\operatorname{disc}(F)|\bigr).
$$

Each coordinate height $h(y_i)$ is bounded by $h(1,y)$ using the projection to $(y_i,1)$. Since $[F:\mathbb Q]\le g$, $|\operatorname{disc}(F)|\le g$ and $\log r\le r$ for $r\ge0$ in the source's real-log convention, the result is

$$
h(y_i)\le G(m+(g+1)+g)(g+1).
$$

The second theorem (original `w864067`, lines 51–53) takes $m=2^{2^{g+12}}$ and $G(v)=\operatorname{ack}(19,v+5)$, the precise function in the recursive projective level estimate. The resulting alternative uses

$$
C(g)=\operatorname{ack}\bigl(19,2^{2^{g+12}}+(g+1)+g+5\bigr)(g+1).
$$

The final `bound` lemma of P.M68881 proves $C(g)\le\operatorname{ackIterate}(19,100,g)$ by the indexed `Control` arithmetic. This is the growth requirement of `ExceptionalOrBoundedHeight` (P.M16746 26–28). The inputs for regular ratio generation, adapted valuation bases and the recursive projective estimate come from earlier parts of the published proof.


### Completing the dimension induction for the degree of a basis witness

The geometric induction step used in the double-exponential bound is w922810 in [P.M61470 116–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L116-L119).
It is proved by w872102 in [P.M34301 8–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M34301.lean#L8-L42).
The numerical recurrence applied afterwards does not replace this proof: the step compares the lower growth estimate for the graded sections with an upper estimate obtained by descending through intermediate fields.
Take $b$ monotone with $b(0)>0$. In the witness problem ([P.M61470 36–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L36-L46)), $k/\overline{\mathbb Q}$ and $K/k$ are finitely generated. The weights are positive and have generic multiplicity one. This means there is a finite $T\subset K$ such that $\mu(O)=1$ for every admissible $O$ containing $T$.
The induction hypothesis is a bound $b(d)$ in each smaller dimension $d<n$, in the version that does not require relative algebraic closedness of the base.
The conclusion in dimension $n$ initially requires that algebraic elements over $k$ in $K$ belong to $k$.
The removal of that condition is a separate theorem at the end of this passage.
The box extraction and the basis-degree bound of a box are used below through their original interfaces w310173 and w018890.

#### The upper growth estimate by field descent

In [P.M84011 11–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84011.lean#L11-L21), let $K/k$ have characteristic zero and let $U$ be a $k$-submodule of $K$.
For an intermediate field $F$, write $r_F(i)$ for the `finrank` over $F$ of the $F$-span of $U^i$.
The abstract lemma allows infinite-dimensional spans, for which `finrank` is zero. In the application $U$ is finitely generated, so these ranks are the ordinary dimensions.
The submodule power $U^i$ uses multiplication in $K$.
Fix a nonnegative real constant $C$ and a positive antitone function $\tau$ on the natural numbers.
For each intermediate field $F$ relatively algebraically closed in $K$, the hypothesis on boxes is
$$
\operatorname{trdeg}_F K=d<n,\quad
\operatorname{Box}(k,F,U^j,N),\quad j>0
\quad\Longrightarrow\quad \tau(d)N\le j,
$$
where $F=K$ is included when $n>0$, since then $d=0<n$.
The extraction input at a field $F$ of positive remaining transcendence degree supplies a nontrivial intermediate extension $F'$ that is relatively algebraically closed in $K$.
It supplies a positive integer $j'$, a real number $r\ge0$, and a rank comparison for every intermediate field $E/F$ of transcendence degree $q$:
$$
r_F(i)\le(ri+1)^q r_E(i)
\qquad(i>0,\ j'\mid i).
$$
It also supplies positive integers $J',N'$ with a box over $F'$ in the $J'$th power of the $F$-span of $U$ and $rJ'\le CN'$.
The divisibility condition on $i$ is part of the extraction input and is retained in the induction.

The strong induction variable in v113546 is the remaining transcendence degree $d=\operatorname{trdeg}_F K$.
At an intermediate stage the data include a positive modulus $j$, an exponent $J$ and a positive box size $N$.
There is a box over $F$ in $U^J$, and a nonnegative real parameter $\rho$ with
$$
\rho J\le(n-d)CN.
$$
For all positive $i$ divisible by $j$, the accumulated estimate is
$$
r_k(i)\le P_d(i)r_F(i),\qquad
P_d(i)=\prod_{x=d}^{n-1}(nCi/\tau(x)+1).
$$
If $J\ne0$, the stronger estimate for an intermediate $E/F$ of transcendence degree $q$ is
$$
r_k(i)\le P_d(i)(\rho i+1)^q r_E(i).
$$
All the product factors are nonnegative because $C\ge0$, $\tau(x)>0$ and $i\ge0$.
These two rank inequalities are separately carried as induction hypotheses; the stronger one is not required when $J=0$.

At $d=0$, the algebraicity criterion for transcendence degree zero says that $K/F$ is algebraic.
Since $F$ is relatively algebraically closed in $K$, every element belongs to the image of $F$.
Thus the dimension of $K$ over $F$ is one.
This is how the source obtains finite dimension even though finite dimension was not a general hypothesis of the descent.
Every $F$-span of $U^i$ consequently has dimension at most one.
For any lower cutoff $m$, the index $i=j(m+1)$ is positive, divisible by $j$, and at least $m$.
Apply the accumulated estimate and replace $r_F(i)$ by one.
The interval of indices in $P_0(i)$ is precisely the initial range of length $n$.
This proves the frequently-at-top conclusion in the base case, not a bound for every $i$ without its divisibility constraint.

For positive $d$, apply the extraction input at $F$.
Write $d'=\operatorname{trdeg}_{F'}K$.
The strict dimension drop follows from the nontriviality of $F'/F$ together with the relative algebraic closedness condition on $F$.
Write $d=p+d'$ with $p\ge1$.
The tower identity for transcendence degree gives $\operatorname{trdeg}_F F'=p$.
We must preserve the old rank information while using the new extraction comparison.
The source chooses a nonnegative parameter $s$ with $s\le r$, $sJ\le(n-d)CN$ and the stronger rank estimate with factor $(si+1)^q$ for indices divisible by $jj'$.
If $rJ\le\rho J$, choose $s=r$.
Then the bound on $sJ$ follows from the previous budget.
Compose the previous accumulated rank inequality with the new extraction comparison at $E$.
The required indices are multiples of both moduli, as follows from divisibility by their product.
If $rJ>\rho J$, choose $s=\rho$.
Since $J\ge0$, this inequality implies $\rho<r$.
It also implies $J\ne0$, so the previous stronger rank estimate is available.
The source uses exactly that estimate in this case.
The choice avoids increasing the old budget when bringing the new rank comparison into the induction.

The boxes are combined in [P.M84011 45–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84011.lean#L45-L57).
The new box over $F'$ can be raised to the $N$th power, multiplying its size by $N$.
The old box over $F$ can be raised to the $N'$th power, multiplying its size by $N'$.
The box-stability input w230998 then combines them along the field tower.
The new box over $F'$ has exponent $JN'+J'N$ and size $NN'$.
In rewriting the submodule in the extraction input the source uses w066715:
the $i$th power of the $F$-span of $U$ equals the $F$-span of $U^i$.
This identity follows from the product-of-spans identity and the transitivity of scalar extension for spans.
It is used here to ensure that the combined box concerns powers of the original $k$-submodule.
The nonnegative parameter $s$ satisfies
$$
s(JN'+J'N)
\le (n-d)CNN'+CNN'
\le (n-d')CNN'.
$$
The first summand uses $sJ\le(n-d)CN$.
The second uses $s\le r$ and $rJ'\le CN'$.
The last inequality uses $d-d'=p\ge1$.
The calculation is valid also when $J=0$.
Both $N$ and $N'$ are positive.

The hypothesis on boxes over smaller-dimensional fields applies to $F'$ viewed as an intermediate field over $k$.
It bounds $\tau(d')NN'$ by $JN'+J'N$.
Multiply by $s\ge0$ and combine with the previous inequality.
Cancel the positive factor $NN'$ to obtain
$$
s\tau(d')\le(n-d')C\le nC.
$$
For every $x$ in the interval $d'\le x<d$, antitonicity gives $\tau(x)\le\tau(d')$.
Thus $s\tau(x)\le nC$.
Dividing by the positive $\tau(x)$ and multiplying by the nonnegative $i$ gives
$$
si+1\le nCi/\tau(x)+1.
$$
Multiplying these $p$ inequalities yields a bound for $(si+1)^p$ by the product of the new factors on the interval $[d',d)$.
Combining this product with the old $P_d(i)$ gives $P_{d'}(i)$.
For an intermediate field $E/F'$ of transcendence degree $q$, the tower formula gives $\operatorname{trdeg}_F E=p+q$.
Apply the stronger estimate with exponent $p+q$ and absorb the first $p$ factors just as above.
The remaining factor is $(si+1)^q$.
For $E=F'$ the remaining exponent is zero, giving the ordinary accumulated estimate.
This establishes both rank inequalities for the next induction stage.
The modulus is now $jj'$, the box is the combined one, and the parameter is $s$.
The strict decrease to $d'$ permits the strong induction hypothesis.
No bound on the number of descent stages other than the dimension decrease is needed.
The resulting conclusion is
$$
\exists^\mathrm{freq} i\to\infty:\quad
r_k(i)\le \prod_{x<n}(nCi/\tau(x)+1).
$$

#### Using the explicit intermediate-field extraction theorem

The wrapper w102136 in [P.M45922 9–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45922.lean#L9-L31) supplies the extraction input required by v113546.
Here $K/k$ is finitely generated, $k$ is relatively algebraically closed in $K$, $U$ is finitely generated and nonzero, and its ratios generate $K$.
Take $n=\operatorname{trdeg}_k K$. The constant for the descent is $C=2^{2(n+2)^2}$.
For any coefficient field $F$ encountered in the descent, $K/F$ remains finitely generated: use the same finite generating set as for $K/k$.
The $F$-span of $U$ is finitely generated by the same finite set of vectors as the original $k$-span.
Its ratios generate $K$ over $F$ since the original ratios already generate over $k$.
Characteristic zero transfers from $k$ to $F$ by injectivity of the algebra map.
Apply w310173 to this span in dimension $d$.
It returns a nontrivial relatively algebraically closed field $F'$ and positive parameters $j,T,j'$ together with a box of size $N$.
The rank comparison w915899 concerns powers of the $j$th power of the $F$-span.
Its parameter $T$ is a natural number.
For indices $i$ divisible by $j$ write $i=ja$.
The rank comparison becomes the desired estimate with real parameter $r=T/j$:
$$
r_F(i)\le(ri+1)^q r_E(i).
$$
The equality of the two versions of the span under scalar extension is w066715.
The equality $r(ja)=Ta$ uses $j>0$.
The box exponent for the original $F$-span is $J=jj'$.
The quantitative part of w310173 gives $Tj'\le 2^{2(d+2)^2}N$.
Positivity of $T,j'$ forces $N>0$.
Since $d\le n$, the right-hand constant is at most $C$.
Consequently $rJ=Tj'\le CN$, as required by the abstract descent.
The wrapper starts that descent with $F=k$, $d=n$, $j=1$, $J=0$, $N=1$, $\rho=0$.
The trivial box condition follows from nonvanishing of the zeroth submodule power and the first clause of w230998.
The accumulated product is empty and the rank comparison reduces to the identity for a $k$-span.
The stronger estimate has the false premise $J\ne0$.
This proves w108477 with the exact constant in its statement.

#### Choosing the least degree and the shifted induction weights

Return to [P.M34301 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M34301.lean#L8-L22).
There is some witness degree $l'$; choose the least degree $l$ satisfying $L_l(D,\mu)$.
In particular $l>0$.
Set $\beta(0)=1$ and $\beta(d+1)=b(d)$.
Monotonicity follows at zero from $b(0)>0$ and at successors from monotonicity of $b$.
Thus every $\beta(d)$ is positive.
The original product over the smaller dimensions equals the product over the shifted range:
$$
\prod_{d<n} b(d)=\prod_{d<n+1}\beta(d).
$$
Put $A=32(n+3)^3$.
The proof splits according to whether $l\le2A\beta(n)$.
The small case is the numerical lemma w445136 in P.M63908 47–50.
Since every other factor is at least one, $\beta(n)$ is at most the product of all the shifted weights.
The numerical size estimate described below bounds $2A$ by $2^{4(n+3)^3}$.
This immediately gives the required induction bound in that case.

In the other case $l>2A\beta(n)$.
The auxiliary field is $M=K(Y)$ with $Y$ the rational-function indeterminate.
The lemma v439092, [P.M63908 8–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L8-L17), proves its finite generation over $k$, the transcendence-basis condition for the tuple $(Y,z)$ and relative algebraic closedness of $k$ in $M$.
Finite generation uses generation of $M$ by the single indeterminate over $K$ and the tower rule.
The new indeterminate is a transcendence basis over $K$, so combining the bases and reindexing by the option type gives the displayed basis over $k$.
For the last property an element of $M$ algebraic over $k$ is algebraic over $K$.
A rational function that is not constant is transcendental over $K$.
Therefore this element is a constant from $K$, and relative algebraic closedness of $k$ in $K$ puts that constant in $k$.
The source chooses a dual derivation frame on $M$ for this enlarged basis.
The graded-span growth input w329354 yields a positive $J$ and a submodule
$$
U=v844034(D,\mu,Y,2lJ)
$$
whose ratios generate $M$.
Its powers satisfy the lower estimate
$$
l(iJ)^{n+1}\le(n+1)!r_k(i)
$$
for every positive $i$.
The submodule is finitely generated and nonzero.
Indeed the lower estimate at $i=1$ excludes the zero submodule since $l,J>0$.
The product rule for the graded spans proves by induction that the $(j+1)$st power of the span at degree $c$ is contained in the span at degree $(j+1)c$.

To apply the upper growth bound in dimension $n+1$, choose
$$
\tau(d)=\frac1{4A\beta(d)J}.
$$
All denominators are positive.
Monotonicity of $\beta$ gives antitonicity of $\tau$.
We must check the box hypothesis for every relatively algebraically closed intermediate $F$ with $\operatorname{trdeg}_F M=d<n+1$.
Suppose there is a box over $F$ in $U^j$ of size $N$, where $j>0$.
If $N=0$, the required inequality is immediate.
Otherwise the power containment for graded spans carries the box into the graded span of degree $w=2ljJ$.
The source performs this by composing the witness inclusion in the box data with the submodule power containment.
The degree is positive.
Let $t=\lfloor w/N\rfloor+1$, so $w\le tN$.
The box degree theorem w018890 now supplies a basis witness of degree $m\le A\beta(d)t$.
For $d=d'+1$ its required smaller-dimensional bound is $b(d')=\beta(d)$, available because $d'<n$.
For $d=0$ no such predecessor hypothesis is needed.
The other hypotheses are exactly those of the box degree theorem: positive bound, relative algebraic closedness over $F$, and the specified transcendence degree.
Leastness of $l$ implies $l\le m$.
Since $\beta(d)\le\beta(n)$, the large case implies $2A\beta(d)<l$.

The arithmetic lemma v455516, [P.M63908 18–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L18-L22), now applies with $C=A\beta(d)$.
It assumes $2C<l$ and $l\le C(\lfloor2ljJ/N\rfloor+1)$.
Multiplying the latter inequality by $N$ and using the division remainder bound gives
$$
lN\le C(2ljJ+N).
$$
The first hypothesis gives $2CN\le lN$.
Combining these inequalities gives $lN\le4CljJ$ and hence $N\le4CjJ$, since $l>0$.
This is precisely $\tau(d)N\le j$.
Thus every box required by the upper growth theorem has the needed inequality.
The argument uses the least witness degree in an essential way; an arbitrary degree with a witness would not provide the lower bound $l\le m$.

#### Comparing the upper and lower growth bounds

The lemma v655071 in [P.M63908 32–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L32-L46) compares the lower estimate with the frequently-at-top upper estimate in dimension $n+1$.
Choose one positive integer $i$ at which the upper estimate holds.
There is such an integer because the upper estimate holds frequently at the at-top filter.
Writing $D_0=(n+1)2^{2(n+3)^2}$, the upper factors are
$$
D_0 i\,4A\beta(d)J+1.
$$
The expression is a natural number cast to the reals, so the inequality converts back to the natural-number rank bound.
Each product term without the final one is positive.
Hence adding one is at most doubling that term.
The resulting bound for each factor is $D_0\,8A\,\beta(d)(iJ)$.
Multiplying over $d<n+1$ yields
$$
r_k(i)\le (D_0\,8A)^{n+1}
(iJ)^{n+1}\prod_{d<n+1}\beta(d).
$$
Substitute into the lower estimate and cancel the positive power $(iJ)^{n+1}$.
This gives
$$
l\le(n+1)!(D_0\,8A)^{n+1}
\prod_{d<n+1}\beta(d).
$$
The constant estimate size, [P.M63908 23–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L23-L31), bounds the first two factors by $2^{4(n+3)^3}$.
It uses $n+3\le2^{n+3}$, $n+1\le2^{n+3}$ and $(n+1)!\le(n+1)^{n+1}$.
Replace each of the factors $n+1$ and $n+3$ by those powers of two, while keeping the explicit powers $8=2^3$ and $32=2^5$.
The exponent after collecting powers is bounded above by $4(n+3)^3$ using the nonnegativity of $n^2,n^3$.
The same size estimate also bounds $2A$ in the small case: the other factors of the size expression are positive and its exponent $n+1$ is positive.
Both cases therefore give the original result
$$
l\le 2^{4(n+3)^3}\prod_{d<n}b(d).
$$
This completes w872102 and explains the factor in the subsequent numerical recurrence.

#### Removing relative algebraic closedness without changing the degree

The second assembly w547041 in [P.M02004 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02004.lean#L8-L22) takes a bound valid under relative algebraic closedness and proves the version without that hypothesis.
It does not enlarge the bound.
Take $F$ to be the relative algebraic closure of $k$ in $K$.
The construction w220534 in [P.M81389 13–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81389.lean#L13-L23) supplies the field and scalar-tower structures with $F$ finitely generated over $\overline{\mathbb Q}$ and $K$ finitely generated over $F$.
The finite generation of the relative algebraic closure as an intermediate field follows from finite generation of $K/k$.
The algebraic closure here means the subfield of elements of $K$ algebraic over $k$, not a separately adjoined algebraic closure of $K$.
An element of $K$ algebraic over $F$ is algebraic over $k$ by transitivity and hence belongs to $F$.
Thus $F$ is relatively algebraically closed in $K$.
Because $F/k$ is algebraic, a tuple is a transcendence basis over $k$ if and only if it is one over $F$.

The relative discrete valuation conditions over the two fields also agree by w628036, [P.M81389 7–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81389.lean#L7-L12).
The discrete-valuation-ring condition is unchanged.
If the ring contains $k$, every element of $F$ is integral over $k$ and therefore integral over the ring.
A valuation ring is integrally closed in its fraction field, so it contains the image of $F$.
The reverse containment follows by the scalar-tower identity.
The equivalence is for the same valuation subring of $K$, not for a choice of a new extension of that valuation.
In particular the generic-multiplicity-one hypothesis transfers using the same finite set of witnesses.

Choose a derivation frame $D'$ over $F$ dual to the original coordinate tuple.
This is possible by preservation of the transcendence basis.
The frame comparison clause of w605964 gives $c\ne0$ and an equivalence of local determinant bounds over $F$ after multiplying by $c^m$ at degree $m$.
Using the equivalence of relative valuation conditions and commuting $c^m$ with the uniformizer twist gives
$$
gc^m\in R_m(D',\mu)\quad\Longleftrightarrow\quad
g\in R_m(D,\mu).
$$
The membership equivalences with the adapted predicates are used at both ends of this calculation.
For a witness at degree $m$ over $k$, replace its nonzero multiplier $g$ by $gc^m$.
The coordinate tuple remains a transcendence basis over $F$.
For each product with a basis coordinate, the membership equivalence gives membership in the new section space.
Conversely for a witness over $F$, divide its multiplier by $c^m$.
Nonvanishing and the inverse membership equivalence follow because $c\ne0$.
Both directions preserve the witness degree exactly.
Apply the original bound over $F$ using the transferred witness, the same positive weights, and the same dimension.
Its output degree is within the unchanged bound, and the inverse witness transport gives a witness at that degree over $k$.
This is w491596, which is applied after each geometric induction step in the numerical assembly of the double-exponential bound.

See [the upper growth descent](../Edition/P/UniformPoints/S/SubspaceGrowthByFieldDescent.lean#L14-L81),
[its explicit wrapper](../Edition/P/UniformPoints/E/ExplicitSubspaceGrowthBound.lean#L14-L36),
[the comparison of lower and upper growth](../Edition/P/UniformPoints/C/CountingBoundsForPositiveWeights.lean#L13-L55),
[the dimension induction](../Edition/P/UniformPoints/T/TranslationAndVolumeAssembly.lean#L13-L47),
[the relative algebraic closure](../Edition/P/UniformPoints/A/AlgebraicBaseChangeAndDimension.lean#L12-L28),
and [the witness transport](../Edition/P/UniformPoints/G/GradedBoundsUnderBaseExtension.lean#L13-L27).

### Why sufficiently high regular ratios generate the function field

The ratio-generation theorem used to choose the common denominator below is not merely a consequence of the definition of general type.
It is the specialization to weight one of a theorem about determinant-controlled sections with varying valuation weights.
The assembly is [P.M83751 8–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83751.lean#L8-L24) (original w105376), using the controlled-ratio theorem from [P.M78904 96–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L96-L113).
The latter uses both a bounded-degree witness theorem and a large-degree generation theorem; the cutoff comes from their combination.
This passage follows those calls and the direct auxiliary proofs in P.M88234 and P.M79677.

#### The weighted section criterion and its zero-degree case

Fix a characteristic-zero base field $k$, a finitely generated extension $K/k$, a transcendence basis $z=(z_i)_{i<n}$, and derivations $D_i$ dual to $z$.
The matrix of the values $D_i(z_j)$ is the identity.
The controlled-ratio theorem also assumes that elements of $K$ algebraic over $k$ belong to the image of $k$.
This last assumption is the relative algebraic closedness predicate v775441, not algebraic closedness of the whole field $K$.
For a function $\mu$ assigning a natural number to every valuation subring, let $V_m(\mu)$ be the $k$-span of the elements satisfying the adapted height predicate w141995 with value-group bound one.
The definition in [P.M61470 17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L17-L19) uses a span, not a priori a subalgebra.
The separate weighted-section properties theorem proves that membership is equivalent to the original adapted height predicate.
It is this equivalence that permits repeated application of the valuation inequalities to elements already known to belong to the span.

For each discrete valuation ring $O$ containing the image of $k$ and each uniformizer $\pi$, the determinant condition controls
$$
v_O\bigl(g\pi^{m-\lceil m/\mu(O)\rceil}\bigr).
$$
The exponent uses the source's natural-number ceiling-division convention, including its zero-denominator case.
The required upper bound is the $m$th power of the valuation of a determinant of the $D_i$ evaluated on a tuple of elements of $O$.
For general value-group bounds, the predicate w141995 also includes a multiplicative factor in that inequality.
Here the factor is one.
In [P.M45545 8–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45545.lean#L8-L16), the field generated over $k$ by all ratios of pairs of determinant-controlled elements at degree $m$ is w546738.
The lemma [P.M88234 13–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L13-L27) identifies the determinant condition phrased with irreducible elements of $O$ with the adapted-height formulation.
In a discrete valuation ring, irreducibility of $\pi$ means that its principal ideal is the maximal ideal.
Membership in the principal ideal is the inequality $v_O(a)\le v_O(\pi)$, expressed by divisibility in the ring.
Membership in the maximal ideal is $v_O(a)<1$.
Thus an irreducible $\pi$ is nonzero, has valuation below one, and bounds the valuation of every element of valuation below one.
Conversely those three conditions identify its principal ideal with the maximal ideal.
This proves the uniformizer equivalence used in both directions of the adapted-height comparison.
The tuple witnessing the determinant inequality can consequently be converted between elements of $O$ and elements of $K$ with membership proofs.
No change in the exponent or the valuation estimate is required.

The resulting field identity is [P.M78904 62–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L62-L66):
$$
F_m(\mu)
 = k\bigl(g/g':g,g'\in V_m(\mu)\bigr).
$$
The statement includes all pairs of elements, with Lean's convention for division by zero.
The notation does not require an independent assertion that every denominator is nonzero.
For nonzero ratios used as generators later, the proof does verify the chosen common denominator is nonzero.
In this notation $L_w(D,\mu)$ means
$$
w>0,\quad
\exists y,g\colon
 y\text{ is a transcendence basis over }k,\quad
 g\ne0,\quad
 g,\ gy_i\in V_w(\mu).
$$
The basis $y$ in this witness need not be the original basis $z$ dual to the derivations.
The parameter $w$ is a degree at which the witness is available.
The finite-exception condition w049370 says that some finite set $T\subset K$ forces $\mu(O)=1$ for the relevant valuation subrings containing $T$.
The controlled-ratio theorem assumes this condition in the stronger form for all valuation subrings containing $T$.

Suppose $K$ is algebraic over $F_w(\mu)$ for some degree $w$.
The goal of the first reduction in [P.M78904 88–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L88-L94) is either to obtain $L_w(D,\mu)$ or to show that every intermediate field is already the top field.
The degree-zero case cannot simply invoke the positive-degree witness theorem.
At degree zero the product rule for adapted-height bounds in [P.M78904 68–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L68-L71) gives multiplicative closure of $V_0(\mu)$.
Both inputs have degree zero and value-group factor one.
Their product has degree $0+0=0$ and factor $1\cdot1=1$.
The finite-exception condition supplies finite generation of this submodule via the weighted-section properties theorem.

The auxiliary lemma triv in [P.M88234 53–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L53-L63) applies to a submodule $U$ whose ratio field makes $K$ algebraic.
It assumes either $U=\{0\}$ or that $U$ is finitely generated as a $k$-module and closed under multiplication.
If $U=\{0\}$, all its elements belong to the bottom intermediate field.
Otherwise every $a\in U$ sends $U$ into itself by multiplication.
The integrality criterion for multiplication on a nonzero finitely generated module gives integrality, hence algebraicity, of $a$ over $k$.
Relative algebraic closedness places $a$ in the bottom intermediate field again.
It follows that every ratio of two members of $U$ lies in that field.
The entire ratio field is therefore bottom.
By the assumed algebraicity of $K$ over the ratio field, every element of $K$ is algebraic over $k$.
Relative algebraic closedness then places all of $K$ in the bottom field.
Every intermediate field equals top in this situation.
This also treats positive degree when $V_w(\mu)=\{0\}$.

For $w>0$ and $V_w(\mu)\ne\{0\}$, the final clause of the first weighted-section-properties conjunction (P.M61470 48–49) gives $L_w(D,\mu)$ from algebraicity over the ratio field.
These are the only cases in low.
The proof does not infer a basis witness from an empty section space.

#### Removing zero multiplicities without changing the desired conclusion

The theorem for a finitely generated base requires all weights to be positive.
The original $\mu$ may have zero values.
The repair in [P.M88234 76–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L76-L111) starts from a genuine $L_l(D,\mu)$ witness with $l>0$, basis $y$ and nonzero $g$.
For any relevant valuation, the height $H_y(O)=\max(1,v_O(y_i))$ is attained by a nonzero element $\beta$ of $\{1\}\cup\{y_i\}$.
The witness bounds $g\beta$ at degree $l$ with factor one.
Multiply by $\beta^{-1}$ to get a bound on $g$ at degree $l$ with factor $H_y(O)^{-1}$.
The equality of valuations of $\beta$ and $H_y(O)$ is why the inverse-height factor is exactly the required one.
The multiplicative property of the adapted-height bounds then proves by induction on $e$ that for every $a\in\{1\}\cup\{y_i\}$,
$$
g\,a\,g^e
$$
has degree $(e+1)l$ and value-group factor $H_y(O)^{-e}$.
For $e=0$ this is the original witness.
For the successor step, multiply by the new bound on $g$; the degrees and inverse-height exponents add.
The valuation-weight function remains $\mu$ throughout this induction.

Apply the height comparison w681056 from [P.M32657 66–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L66-L67) to the finite tuple enumerating $T$, whose entries are algebraic over $k(y)$, and the basis $y$.
Every element of $T$ is algebraic over $k(y)$, because $y$ is a transcendence basis.
The input gives a nonzero multiplier $d$, an exponent $e$, and a height inequality for $d$ in terms of the heights of $y$ and $T$.
In the local multiplication step of lines 93–96, that inequality is used in the form
$$
v_O(d)H_y(O)^{-e}\le H_T(O)^{-1}.
$$
Here $H_T(O)$ is the height of the tuple enumerating $T$.
Set $w=(e+1)l$, which is strictly positive, and $G=d\,g^{e+1}$.
It is nonzero because both $d$ and $g$ are nonzero.
For every $a$ in the witness set the new product $Ga$ satisfies the bound at degree $w$ with the inverse-$H_T$ factor.

Define $\nu(O)=w$ when $\mu(O)=0$, and $\nu(O)=\mu(O)$ otherwise.
To prove the determinant inequality for this new weight, distinguish the two cases.
If $\mu(O)\ne0$, the weight is unchanged and $H_T(O)^{-1}\le1$, so the stronger estimate implies the desired one.
If $\mu(O)=0$, the assumption on $T$ implies that some $t\in T$ is not in $O$.
Consequently $v_O(t)>1$ and $t^{-1}$ has valuation below one.
The uniformizer property gives $v_O(t^{-1})\le v_O(\pi)$.
Since $H_T(O)\ge v_O(t)$, it follows that $H_T(O)^{-1}\le v_O(\pi)$.
Multiplication of the controlled expression by $\pi^{-1}$ therefore allows its value-group factor to be increased to one.
The old exponent at $\mu(O)=0$ is $w$, whereas at the new positive weight $w$ it is $w-1$.
The cancellation of one factor of $\pi$ is exactly this change of exponent.
The proof explicitly uses ceiling division by zero and ceiling division of $w$ by itself.
It yields $L_w(D,\nu)$ with the same transcendence basis $y$ and the new common multiplier $G$.

The theorem reduce2 (original v040221), [P.M78904 73–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L73-L86), packages the local repair.
The new weight is positive at every valuation.
It still has generic multiplicity one, witnessed by the same finite set $T$:
if $T\subseteq O$, the old weight was one and the repaired weight is unchanged.
The weight-monotonicity clause of the control-assignment theorem shows
$$
V_m(\nu)\subseteq V_m(\mu)
\quad\text{for every }m .
$$
At an old nonzero weight the two weights agree; at an old zero weight the special zero-weight clause of that theorem applies.
It is not necessary to assert ordinary monotonicity in a numerical weight without this exceptional clause.
Thus generating $K$ using the repaired weights suffices for generating it using the original weights.

#### The double-exponential witness bound

The bounded witness theorem is assembled from the induction interfaces in [P.M61470 46–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L46-L53) and [P.M61470 119–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L119-L121).
For a base field finitely generated over $\overline{\mathbb Q}$, the predicate v413262 asks for a positive-degree basis witness of degree at most a given bound $B$ whenever one exists.
The first argument of v413262 is a proposition.
When it is true the relative algebraic closedness hypothesis on $K/k$ is required; when false the implication requiring that hypothesis is vacuous.
The dimension is the number of derivations.
The weights must be positive, and the finite-exception condition is retained.
The induction-step input uses all dimensions $d<n$, with their bounds $b(d)$ in the false version.
It supplies the true version in dimension $n$ at
$$
2^{4(n+3)^3}\prod_{d<n} b(d).
$$
Its assumptions include monotonicity of $b$ and positivity of $b(0)$.
The remove-companion input turns the true version into the false version at the same bound.
The numerical induction below therefore applies to the false version throughout, without losing the relative algebraic closedness assumption in any theorem that still needs it.

The exact recurrence in [P.M79677 4–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79677.lean#L4-L14) is
$$
e_0=108,\qquad
e_{n+1}=2e_n+12n^2+84n+148 .
$$
Its key identity is
$$
e_n=4(n+3)^3+\sum_{d<n}e_d.
$$
For $n=0$ the sum is empty and $4\cdot3^3=108$.
At the successor step the new sum is the previous sum plus $e_n$.
Subtracting the previous cubic contribution from the next cubic contribution gives $12n^2+84n+148$.
Inserting the induction hypothesis yields the stated recurrence.
Exponentiation with base two turns the identity into
$$
2^{4(n+3)^3}\prod_{d<n}2^{e_d}=2^{e_n}.
$$
The exponents are nondecreasing by the recurrence, hence so is the bound function $b(n)=2^{e_n}$.
Also $b(0)>0$.
The strong-induction lemma v777704 in lines 23–25 uses exactly this $b$.
At dimension $n$ the strong induction hypotheses provide every needed $p(d,b(d))$ with $d<n$.
The product identity rewrites the resulting bound as $b(n)$.

For the final numerical comparison the source proves the stronger invariant
$$
e_n+12n^2+108n+268\le 2^{n+10}
$$
by ordinary induction (P.M79677 15–22).
At zero, the left side is $108+268$.
For the successor step, twice the previous polynomial correction is
$24n^2+216n+536$.
The new recurrence correction plus the new polynomial correction is
$12n^2+84n+148+12(n+1)^2+108(n+1)+268$.
Expanding gives $24n^2+216n+536$ again.
Thus twice the previous bound supplies the new one.
Dropping the nonnegative correction and exponentiating gives $2^{e_n}\le2^{2^{n+10}}$.
The theorem mono in [P.M72162 5–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72162.lean#L5-L9) increases a witness bound by retaining the very same witness degree.
The theorem all first applies the strong induction with the geometric induction-step and companion-removal inputs composed, then uses mono with this numerical comparison.
Hence the false-version witness theorem holds at $B=2^{2^{n+10}}$ in every dimension.
This does not re-prove the geometric induction step; it traces exactly the numerical argument and the logical change of the first proposition argument.

The final degree comparison is a different bound, [P.M88234 65–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L65-L74).
Given $l\le B=2^{2^{n+10}}$ and $m\ge2^{2^{n+12}}$, the source shows $(n+2)(l+1)^2\le m$.
Indeed $n+10<B$, so $n+2\le B$; also $l+1\le2B$ and $4\le B$.
The calculation is
$$
(n+2)(l+1)^2\le B(2B)^2=4B^3\le B^4=2^{2^{n+12}}.
$$
The fourth power arises from the two-unit increase in the inner exponent.
This explains the shift from $n+10$ in the basis-witness bound to $n+12$ in the field-generation cutoff.
The large-degree generation input w026154 has precisely the hypothesis $m\ge(n+2)(l+1)^2$.

#### Descent to a finitely generated base and lifting the sections

In [P.M78904 14–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L14-L38), the base is first assumed to have an algebra structure over $\overline{\mathbb Q}$ but need not itself be finitely generated over it.
The proof reduces to a finite model containing the original coordinates $z_i$, the witness coordinates $y_i$, and the nonzero multiplier $g$.
The model lemma [P.M88234 29–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L29-L46) applies more generally to a tower $q\subset\Omega\subset R$ and a finite subset $A\subset R$.
Assume $R/\Omega$ is finitely generated and $\Omega$ is relatively algebraically closed in $R$.
The finite-descent input supplies finite sets $s\subset\Omega$ and $G_0\subset R$, with $A\subseteq G_0$.
It gives generation of $R$ from $G_0$ over $\Omega$ and preservation of transcendence degree for intermediate coefficient fields containing $s$.
Form $R_1=q(\operatorname{image}(s),G_0)$ inside $R$.
It is finitely generated over $q$ because the displayed generating set is finite.
Take $\Omega_0$ to be its inverse image under the embedding of $\Omega$ in $R$.
The equivalence $x\in\Omega_0\iff x\in R_1$ under that embedding gives $s\subseteq\Omega_0$.
Let $R_0=\Omega_0(G_0)$ inside $R$.
Its image together with $\Omega$ generates $R$, by generation from $G_0$ over $\Omega$.
The transcendence-degree equality follows from the finite-descent input, since $\Omega_0$ contains $s$.
These are the two requirements of the embedding comparison used for base change.

The image of $\Omega_0$ is an intermediate subfield of the finitely generated field $R_1$ over $q$.
The finite-generation theorem for intermediate fields gives finite generation of this image; transport it back along the induced field equivalence.
The extension $R_0/\Omega_0$ is finitely generated by the finite set $G_0$.
To check relative algebraic closedness, take an element of $R_0$ algebraic over $\Omega_0$.
Its image in $R$ is algebraic over $\Omega$ by extension of scalars and hence lies in the image of $\Omega$.
On the other hand it belongs to $R_1$, since the generators and the images of $\Omega_0$ lie there.
Its preimage in $\Omega$ therefore belongs to $\Omega_0$ by the defining inverse-image condition.
This proves relative algebraic closedness in the smaller model as well.

The lemma [P.M88234 48–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L48-L51) transports transcendence bases along an embedding with the two comparison properties just obtained.
In the forward direction, the base-change theorem gives independence and algebraicity over the field generated by the image tuple.
In the reverse direction, independence descends by restriction of scalars and injectivity.
The preserved transcendence degree and the finite index type give the maximal cardinality needed for the original tuple to be a transcendence basis.
Thus both the original duality basis and the basis occurring in $L_w$ can be lifted to the finite model, where they remain transcendence bases.

Apply the finite-model lemma with $q=\overline{\mathbb Q}$ and the finite set consisting of $z,y,g$.
Call the smaller fields $k_1,K_1$ and write $j:K_1\to K$ for the inclusion.
The original $z,y,g$ are images of $z_1,y_1,g_1$ in $K_1$, with $g_1\ne0$ by injectivity.
The derivation-frame theorem supplies derivations $D_1$ over $k_1$ dual to $z_1$.
Choose the option-indexed tuple $b$ of length $n+1$ in $K_1$:
$b_{\mathrm{none}}=g_1$ and $b_{\mathrm{some}(i)}=g_1y_{1,i}$.
Its images are exactly the elements of the original basis witness.
The second weighted-section-transfer clause (P.M61470 54–56) applies at the original positive degree $w$ and positive weights $\mu$.
It gives uniform level control of every $b_i$ in the smaller field.
It also guarantees that for every degree $m$, the image of every element of the section space with the smaller model's canonical weight belongs to the original space $V_m(\mu)$.

The canonical weight in P.M61470 19 is a maximum of one and an infimum of admissible positive weights for the finite tuple $b$.
It is positive by construction.
The second clause of the weighted-section properties gives the finite-exception condition and membership of each $b_i$ in that canonical space at degree $w$.
Consequently $y_1,g_1$ give the smaller-field witness $L_w$.
Apply the double-exponential basis-degree bound in dimension $n$ over $k_1$.
This is permitted because $k_1$ is finitely generated over $\overline{\mathbb Q}$.
The output is another witness, now at some $l\le2^{2^{n+10}}$.
The proof does not require that this new witness have the original basis or common multiplier.
At $m\ge2^{2^{n+12}}$, the numerical comparison just proved verifies the large-degree generation hypothesis.
It follows that ratios of the canonical sections generate $K_1$ over $k_1$.
Because the image of $K_1$ together with $k$ generates $K$, the ratio-generation transport lemma gives generation over $k$ by ratios from the $k$-span of the image sections.
Every generator of that span belongs to the original section space by the weighted-section-transfer clause.
The inclusion extends to the span.
Monotonicity of ratio generation under inclusion, P.M78904 12, gives generation of $K$ by ratios from $V_m(\mu)$.
This proves mid without imposing finite generation on the original base field over $\overline{\mathbb Q}$.

#### Extending the base to contain algebraic numbers and descending the result

The theorem top in [P.M78904 40–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L40-L60) removes the assumption that $k$ contains $\overline{\mathbb Q}$.
Take $F$ to be an algebraic closure of $k$.
Since $k$ has characteristic zero, there is an embedding of $\overline{\mathbb Q}$ into $F$ over $\mathbb Q$.
Use the base-change input to obtain an extension $L/F$ and a $k$-embedding $j:K\to L$ with the generating-image and equal-transcendence-degree properties.
This is not a choice of an arbitrary field extension lacking those properties.
The original finite generation and the generating-image condition give finite generation of $L/F$.
The transported $jz$ is a transcendence basis over $F$ by the preceding basis comparison.
Choose the derivations $D'$ dual to that basis.

Pull the valuation weight to $L$ by the definition in P.M61470 34.
The value is one when the valuation ring contains every image of an element of $K$.
Otherwise it is the old weight of the inverse-image valuation subring.
In both branches the new weight $\nu$ is positive.
The first weighted-section-transfer clause, using the finite-exception condition for $\mu$, gives the equality
$$
V_m(D',\nu)=\operatorname{span}_F j(V_m(D,\mu))
$$
at every degree.
The original basis witness $y,G$ transports to a witness with $jy,jG$:
the basis comparison preserves the basis condition, the embedding preserves nonvanishing, and the span equality supplies section membership.
The base-change input also supplies the relative algebraic closedness condition needed for mid on $L/F$.
That theorem now gives ratio generation over $F$ at the same cutoff $2^{2^{n+12}}$.
Substitute the equality of section spaces in that conclusion.
The descent step uses preservation of linear independence. If a family in $K$ is linearly independent over $k$, its image under $j$ is linearly independent over $F$ ([P.M32657 84–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L84-L85)).
The ratio-field descent lemma uses this property in P.M78904 line 60 to deduce generation over $k$ by ratios of the original sections.
The conclusion depends on this descent lemma, not on an assumption that a general field extension reflects equality of arbitrary intermediate fields.

Combining low, the positivity repair and top gives w283281 in [P.M78904 96–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L96-L103).
In the nontrivial case the repaired section spaces generate, so the inclusion into the old spaces implies generation there as well.
Rewrite the field of determinant-controlled ratios using the identity above.
In the degenerate case low has proved every intermediate field is top, and the conclusion follows directly.
The final wrapper w504903 (lines 105–113) converts the finite-generation, transcendence-basis and dual-matrix hypotheses into the derivation-frame structure.
The witness that some controlled-ratio field makes $K$ algebraic supplies its degree $l$.
The theorem applies for every $m$ at least the stated double-exponential cutoff, not just for one degree produced by the proof.
This is the predicate w206550 in P.M45545 15–16.

#### Recovering the ordinary regular-ratio theorem

In [P.M83751 8–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83751.lean#L8-L24) the weight is constantly one.
Then $\lceil m/1\rceil=m$ and the uniformizer twist has exponent zero.
The controlled condition is independent of the uniformizer.
Every discrete valuation ring has an irreducible element, which allows the uniformizer quantifier to be eliminated in the forward direction.
The reverse direction simply reinstates it.
For any tuple $u$ in the valuation ring, the inequality
$v_O(g)\le v_O(\det(D_i(u_j))^m)$
is equivalent to existence of an element of $O$ multiplying that determinant power to give $g$.
The valuation-divisibility equivalence includes the possible zero determinant.
Together with commutation of the existential quantifiers this is exactly the regular-section definition, GT.v703907.
Therefore the field of controlled ratios at weight one is the field of ratios of regular sections of order $m$.

The general-type input w710439 in P.M32657 line 68, used here in line 18, supplies an order $l>0$ and a nonzero $g$ with the local determinant estimates including the height of the original basis $z$.
For an element $a$ satisfying $v_O(a)\le H_z(O)$ at every valuation ring, multiply this estimate by $a$.
The inequality $v_O(a)H_z(O)^{-1}\le1$ changes the value-group factor to one.
Thus $ag$ is controlled at order $l$ and weight one.
Apply this first to each $a=z_i$, and then to $a=1$.
Each $z_i$ is the ratio $(z_i g)/(1g)$ of two controlled elements, since $g\ne0$.
The field of controlled ratios at order $l$ contains the field generated by $z$.
The transcendence basis condition makes $K$ algebraic over the latter field and therefore over the controlled-ratio field.
The finite-exception condition holds for the constantly-one weights with the empty finite set.
Apply w206550 to obtain the top intermediate field at every order $m\ge2^{2^{n+12}}$.
Finally the regular-section equivalence identifies that conclusion with w380666, the ordinary regular-ratio generation theorem.
In the source assembly [P.M22716 72–78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L72-L78), the double-exponential witness theorem, the large-degree generation theorem and the controlled-ratio theorem are already proved inputs of this final step.
In P.M22716 line 75, w052666 applies w514042, which passes the general-type input to w105376 in [P.M75758 line 5](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75758.lean#L5). The application below in P.M68881 uses the full hypotheses and the same cutoff.

See [the reading filtration auxiliaries](../Edition/P/UniformPoints/F/FiltrationAuxiliaryFacts.lean#L19-L117),
[the controlled-ratio field proof](../Edition/P/UniformPoints/D/DerivationFiltrationGeneratesField.lean#L18-L119),
[the recurrence](../Edition/P/UniformPoints/D/DoubleExponentialInductionBounds.lean#L9-L33),
[the witness-bound assembly](../Edition/P/UniformPoints/D/DoubleExponentialBasisDegreeBound.lean#L10-L14),
and [the ordinary ratio-generation theorem](../Edition/P/UniformPoints/G/GeneralTypeRatioGeneration.lean#L14-L30).

### Choosing a common regular denominator

The height argument needs a transcendence basis of regular ratios with one common denominator. The proof chooses this basis in [P.M68881 88–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L88-L126) (original `w229921`, reading [exists_regular_independent_ratios](../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L93-L131)). Its ratio-generation input is the predicate `w380666` of [P.M45545 12–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45545.lean#L12-L17), [generalTypeRatiosGenerate](../Edition/P/UniformPoints/D/DeterminantControlledRatioFields.lean#L18-L23). It requires finite generation, characteristic zero, relative algebraic closedness of the base, a transcendence basis and dual derivations. It says that, for a general-type extension and $m\ge 2^{2^{n+12}}$, the field generated by all ratios of regular elements of order $m$ is the whole extension.

**Change the base (lines 91–104).** Set $\Omega$ to the relative algebraic closure of $k$ in $K$. The original basis $z$ remains a transcendence basis over $\Omega$. The source supplies finite generation over $\Omega$, relative algebraic closedness, and general type over $\Omega$ by the base-change input. The dual-derivation input supplies derivations $D_i$ over $\Omega$ with $D_i(z_j)=\delta_{ij}$. The ratio-generation predicate is now applicable. To descend regularity to $k$, take a discrete valuation ring $O$ containing $k$. Every element of $\Omega$ is integral over $O$ because it is algebraic over $k$. Integral closedness of $O$ puts that element in $O$. Thus the same local regularity witnesses work for the restricted derivations over $k$.

**Find a nonzero regular element (lines 105–114).** If $n=0$, the element $1$ is regular using the determinant of the empty matrix. If $n>0$ and every regular element were zero, all the generating ratios would vanish. The generated intermediate field would be the bottom field $\Omega$, contradicting the transcendence of $z_0$ over $\Omega$. Choose a nonzero regular element $g$.

**Use one denominator (lines 115–126).** Write $S=\{a\in K:ag\text{ is regular of order }m\}$, with regularity still taken for the derivations over $\Omega$. For every ratio $u/v$ of regular elements, the source rewrites it as

$$
\frac{u}{v}=\frac{u/g}{v/g}.
$$

Both $u/g$ and $v/g$ belong to $S$ since $g\ne0$. The identity also holds when $v=0$, since division by zero in Lean gives zero. This establishes $\Omega(S)=K$ by the preceding ratio-generation result. The algebra generated by $S$ therefore has $K$ algebraic over it, and the source chooses a transcendence basis contained in $S$. Its cardinality equals that of the original basis $z$, so it can be indexed as $(a_i)_{i<n}$. Define $f_0=g$ and $f_{i+1}=a_i g$. Each element is nonzero (basis elements are nonzero), and each is regular of order $m$. Apply the regularity descent above. Finally $f_{i+1}/f_0=a_i$, so the ratios are algebraically independent over $\Omega$ and hence over $k$.

The conclusion keeps the original transcendence basis $z$ for the duality condition on the derivations. The new independent ratios may differ from those coordinates. This is exactly the tuple of regular elements used in P.M29257. The proof uses the ratio-generation theorem and the two earlier inputs rather than deriving the generation bound anew.

### Uniform containment of scaled powers in a bigraded system

The step w981201 of project 04 is a uniform containment theorem for the powers of a generated submodule.
It is the input assembled by w072863 in [P.M81563 8–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81563.lean#L8-L14) and invoked at P.M22716 52,55.
Its role in the box comparison is to obtain a bound on the second index of a bigraded system that does not grow with the exponent of the power.
The two indices must be tracked separately: the first is allowed to grow linearly, whereas the second must be a single integer chosen in advance.
The proof combines a submodule iteration lemma with a local correction obtained from a differential determinant and then uses the finite family of normalized charts.
We describe those arguments in their dependency order, before returning to the exact statement w981201.

#### The system and the required chart data

The interfaces are in [P.M61470 25–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L25-L33) and [66–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L66-L68).
Write $k=\overline{\mathbb Q}\subseteq F\subseteq K\subseteq S$ and suppress compatible field inclusions in products. In [P.M43977 33–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43977.lean#L33-L37), $s$ is a transcendence basis of $F/k$, $D$ is dual to $y$ over $F$ and $\Delta$ is dual to $(s,\xi,y)$ over $k$.
The algebra maps from $K$ and $F$ to $S$ are the ones in the original scalar tower.
There is a family $\Psi(c,d)$ of $F$-submodules of $S$ indexed by two natural numbers.
The unit hypotheses are $1\in\Psi(0,0)$ and $1\in\Psi(1,0)$, and each coordinate $x_i$ of the given generating tuple maps into $\Psi(0,1)$.
The product hypothesis is
$$
\Psi(c,d)\Psi(c',d')\subseteq\Psi(c+c',d+d').
$$
No general nesting in either grading is assumed in the definition.
In particular the proof cannot enlarge the second grading just by appealing to an unspecified filtration.
The operation of multiplying by $1\in\Psi(1,0)$ increases the first grading by one.

For a derivation frame $\Delta$, put $J_\Delta(v)=\det(\Delta_i v_j)$ and use the normalized determinant
$$
H_\Delta(v)=J_\Delta(v)/\prod_i v_i.
$$
The third clause of w751243 is the extension rule, which involves a polynomial $P$ over $k$ and an exponent $\gamma$ in its support.
For $J_\Delta(v)\ne0$, $n>0$, and $r\equiv1\pmod n$, the rule takes the hypotheses
$$
g^n\in\Psi(nc,nd),\qquad
g^r P(v)\big/\prod_i v_i^{\gamma_i}\cdot H_\Delta(v)/\Theta\in\Psi(c',rd)
$$
and gives $gH_\Delta(v)/\Theta\in\Psi(c+1,d)$.
The integer $c'$ in the second membership need not be the same as $c$.
The support requirement on $\gamma$ and the congruence on $r$ are part of the rule.
In the local correction proof below, $n=1$, so the congruence is automatic; the second membership still requires a carefully constructed higher power.
Here $\Theta$ denotes its image in the ambient field.

The generating-chart condition w691164 in P.M61470 27–28 uses a tuple $x$ containing $1$ and generating the field over the stated base.
There are finitely many nonzero $X_i$ in its range.
On the chart indexed by $i$, put $A_i=\{x_j/X_i:j\}$.
For each chart there is the alternative w189078 of lines 25–26: either all the target generators belong to $A_i$, or there are $\epsilon,l,h,B$ with the listed logarithmic-Jacobian and denominator properties.
The second alternative requires $J_D(h)\ne0$, $l\ne0$, $l\in A_i$, and either $\epsilon=l$ or $\epsilon=1$ with $l^{-1}$ among the prescribed elements $b_j$.
Both $l^B h_j$ and $l^B/h_j$ belong to $A_i$ for all $j$.
Moreover, every target generator, and also $1$, divided by
$$
\bigl(\epsilon H_D(h)/\Theta\bigr)^m
$$
belongs to $A_i$.
The additional chart-family hypothesis is an eventual divisibility of span powers: for each $c$ there is $e$ with
$$
V^{c+e}\subseteq \operatorname{span}_F\{X_i^c:i\}\,V^e,
\qquad V=\operatorname{span}_F(\operatorname{range}x).
$$
The analogous condition in w691164 is over its stated ground field, and the proof of w981201 uses that condition with ground field $F$.
This is a hypothesis of the power-containment argument, not a consequence asserted for every finite generating tuple.

#### An iteration lemma for powers of submodules

The purely algebraic input is [P.M80409 9–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80409.lean#L9-L18) and [39–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80409.lean#L39-L79).
The first lemma w857491 in this module says that if multiplication by $z$ carries $G$ into $V$, then multiplication by $z^k$ carries $G^k$ into $V^k$ for every natural $k$.
The base case is the unit submodule, for which the multiplier is $1$.
For the successor case, write the power of $G$ as the product $G^kG$.
The multiplication-membership induction first considers $f f'$ with $f\in G^k$ and $f'\in G$.
The factor $z^{k+1} f f'$ is the product of $z^k f$ and $z f'$.
These belong to $V^k$ and $V$, respectively, giving the asserted membership.
The additive step uses distributivity and closure of a submodule under addition.

For v537254 let $\Phi(w)$ be a family of $F$-submodules of $K$ with one grading.
Take two submodules $V,G$ and chart-dependent elements $X_i,E_i,L_i$ with $L_i\ne0$.
The integer parameters $p,q,m,W,r,N$ are those of the original lemma.
The step hypothesis says that if $\rho V^{c+p}\subseteq\Phi(w)$ then
$$
\rho E_i L_i X_i^p V^c\subseteq\Phi(w+q).
$$
Thus each step consumes $p$ factors of the reserved power and increases the grading by $q$.
For all $i$, the multiplication by $X_i/L_i^m$ carries $G$ into $V$.
The other numerator hypothesis is that there exists $u_i\in V^r$ with $aX_i^r=E_i^W u_i$.
This hypothesis is needed even though in the later application the parameter $r$ will be zero.
Put
$$
C=p(mW)+W+rm,\qquad D=C+N.
$$
The spanning assumption is $V^D\subseteq \operatorname{span}_F\{X_i^C:i\} V^N$, and the starting membership is $V^D\subseteq\Phi(0)$.
The conclusion is
$$
a^{mJ}f v\in\Phi(qmWJ)
\quad\text{for }f\in G^{WJ},\ v\in V^D.
$$
The same $D$ is used at all $J$.

First iterate the step hypothesis $k$ times.
The induction on $k$ shows that $\rho V^{c+pk}\subseteq\Phi(w)$ implies
$$
\rho(E_iL_iX_i^p)^kV^c\subseteq\Phi(w+qk).
$$
For $k=0$ this is the initial containment itself.
For $k+1$, apply the induction with the remaining index $c+p$.
The resulting membership for all of $V^{c+p}$ allows one more use of the step hypothesis.
The equality of the resulting first index with $w+q(k+1)$ is the distributive law in the natural numbers.

The main induction is on $J$.
For $J=0$, $f$ lies in the unit submodule and the claim follows by multiplying its scalar by the element of $V^D$ and using the base membership.
For $J+1$, express $G^{W(J+1)}$ as $G^{WJ}G^W$.
The source proves membership on a product $f f'$ with $f\in G^{WJ}$ and $f'\in G^W$, then extends by the submodule multiplication induction.
Use the spanning hypothesis on $v\in V^D$ and apply the second multiplication induction.
Linearity in the span of the chart powers reduces the calculation to $v=tX_i^C$ for $t\in V^N$.
For this particular $i$, choose $u_i$ from the numerator hypothesis.
By w857491, $(X_i/L_i^m)^W f'$ belongs to $V^W$.
The power $u_i^m$ belongs to $V^{rm}$.
Hence
$$
v_*=(X_i/L_i^m)^W f'\,u_i^m t
\in V^{W+rm+N}.
$$
At stage $J$ the induction hypothesis is a membership for every element of $V^D$.
As $D=(W+rm+N)+p(mW)$, it can be fed into the iterated step with $k=mW$ and remaining exponent $W+rm+N$.
This gives the membership of
$$
a^{mJ} f\,(E_iL_iX_i^p)^{mW} v_*
\quad\text{in }\Phi(qmWJ+qmW).
$$
The identity $aX_i^r=E_i^W u_i$, raised to the power $m$, yields
$$
E_i^{mW} u_i^m=a^m X_i^{rm}.
$$
Because $L_i\ne0$,
$$
L_i^{mW}(X_i/L_i^m)^W=X_i^W.
$$
Substituting these two equalities into the displayed member gives
$$
a^{m(J+1)}f f' t X_i^{p(mW)+W+rm}.
$$
The exponent of $X_i$ is exactly $C$, the exponent used in the spanning hypothesis.
The grading is $qmW(J+1)$.
This establishes the induction without enlarging the reserved exponent $D$.
Both multiplication inductions extend the result from the displayed products to the full submodules.
This is the reason the chart-power decomposition is used anew at every stage, rather than reserving more coordinate factors for every new $J$.

The corresponding reading results are [scale2 and normalize_with_positions](../Edition/P/AdditionalResults/S/SubmodulePowerFiltrationBounds.lean#L15-L85).

#### A subalgebra that records the denominators

The local determinant calculation needs a ring of elements whose denominators can be absorbed in powers of a fixed chart.
In [P.M97993 12–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97993.lean#L12-L40), take $X\in V$ and elements $e_j$ with $Xe_j\in V$.
For nonnegative exponents $\nu_j$ and $n\ge\sum_j\nu_j$, v454453 gives
$$
X^n\prod_j e_j^{\nu_j}\in V^n.
$$
To prove this, multiply the elements $(Xe_j)^{\nu_j}$ using submodule powers.
A finite-set induction makes the product belong to the power with exponent $\sum_j\nu_j$.
Supply the remaining $n-\sum_j\nu_j$ factors by $X$.
Collecting the powers of $X$ gives the formula.
The inequality on $n$ matters; the proof does not claim this membership for an arbitrary number of factors $X$.

The subalgebra w492462 consists of the elements $z\in K$ admitting $n$ and $\nu$ with
$$
zX^n\prod_j e_j^{\nu_j}\in V^n.
$$
At this point the definition does not require the $e_j$ to be nonzero.
Closure under products uses the witnesses $(n+n',\nu+\nu')$ for a product of elements with the two original witnesses.
For closure under sums the original chooses the exponent
$$
n+n'+\sum_j\nu_j+\sum_j\nu'_j
$$
and the multi-index $\nu+\nu'$.
To put both summands in this same power, multiply the first member by the extra factors for $\nu'$ with exponent $n'+\sum\nu+\sum\nu'$.
For the second member use the extra factors for $\nu$ with exponent $n+\sum\nu+\sum\nu'$.
Both auxiliary memberships follow from v454453.
The two products now belong to the same power by the addition identity for powers of submodules.
Adding them and distributing the common multiplier proves closure under addition.
The image of an element of $F$ has witnesses $n=0,\nu=0$.
This proves the required subalgebra structure.

The nonzeroness hypotheses on $e_j$ are imposed in v116123 of lines 42–49, which admits Laurent monomials in the subalgebra.
For the generator $e_j$ itself, use exponent $1$ of $X$ and zero multi-index, since $Xe_j\in V$.
For its inverse use exponent zero of $X$ and the multi-index supported at $j$ with value $1$.
The defining product is then $e_j^{-1}e_j=1$, in the unit submodule.
Writing an integer exponent as a nonnegative exponent or the negative of one proves membership for each Laurent factor.
Taking products proves the general Laurent-monomial assertion.

In w972899, [P.M97993 51–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97993.lean#L51-L60), assume $X\ne0$, the tuple $x$ contains $1$, and the tuple generates $K/F$ as a field.
Let a subalgebra $R$ contain every $x_i/X$.
The ratio corresponding to the coordinate $1$ is $1/X$.
Dividing any $x_i/X$ by that element recovers $x_i$ in the field generated by the normalized coordinates.
It follows that the normalized coordinates also generate $K$ as a field.
Every $b\in K$ therefore has a rational-expression presentation in them, with numerator and denominator polynomial evaluations over $F$.
Both evaluations belong to $R$ by closure of a subalgebra under polynomial evaluation.
This yields $b=p/q$ with $p,q\in R$.
It does not require $R$ itself to be a field.

The next lemma w578716, lines 62–76, clears a denominator using a polynomial in a transcendence basis $u$ over $k$ that lies in $R$.
It takes $p,q\in R$.
If $q=0$, the source uses the polynomial $1$, since division by zero is totalized to zero.
Otherwise $q$ is algebraic over the subalgebra generated by the basis.
The algebraicity lemma produces an element $t$ in the subalgebra obtained by adjoining $q$ to that basis subalgebra, with
$$
qt=P(u)\ne0
$$
for a polynomial $P$ over $k$.
The polynomial representation of the nonzero element in the basis subalgebra implies $P\ne0$.
Since $R$ contains the basis and $q$, algebra-adjoin induction gives $t\in R$.
Thus $P(u)(p/q)=pt$ belongs to $R$.
Only this cleared element is asserted to belong to $R$; the inverse of the denominator need not belong to it.

#### Changing the determinant frame and lifting a support monomial

The Jacobian criterion w882322 is in [P.M97993 80–93](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97993.lean#L80-L93).
Here $y$ is a transcendence basis of $K/F$, the field has characteristic zero, and the determinant $J_D(h)$ is nonzero.
For any polynomial $P$ over $F$, polynomial induction gives the chain rule
$$
D_a(P(h))=\sum_i D_a(h_i)(\partial_i P)(h).
$$
It is zero on a constant polynomial.
It respects sums by linearity.
For multiplication by a variable the derivation product rule produces the additional term, which agrees with the partial derivative of that variable.
The source uses this identity for a polynomial relation among the $h_i$.
For each polynomial in the evaluation kernel, the vector of its evaluated partial derivatives is annihilated by the invertible Jacobian matrix.
Consequently all its partial derivatives are again in that kernel.
The characteristic-zero polynomial lemma v717013 says that a nonzero kernel stable in this way would contain $1$.
The evaluation kernel is proper, so there is no nonzero relation.
This proves algebraic independence of $h$.
The tuple has the same index type as the transcendence basis $y$, so the cardinality criterion upgrades its independence to a transcendence basis.
In particular every $h_i$ is nonzero.

To use the extension rule one must pass from a polynomial in the coefficient-field and local-frame coordinates to one in the larger frame.
The support-preserving lift w876644 in [P.M97993 133–154](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97993.lean#L133-L154) handles this passage.
Let $s$ be the coefficient-field basis, $\xi$ the additional ambient coordinates, and $h$ the local frame.
The old variable type is the disjoint sum of the indices for $s$ and $h$.
Inject it into the disjoint sum for $s,\xi,h$ by leaving the first block unchanged and skipping the middle block.
Rename $P$ along this injection and transport $\gamma$ by extension of its domain.
The coefficient at the transported exponent is the original coefficient, by injectivity of the variable map.
Thus the new exponent $\gamma'$ belongs to the support of the renamed polynomial $P'$.
Evaluation of $P'$ at the combined frame equals the image of $P(s,h)$.
This is the evaluation-renaming identity, with the scalar tower identifying the two images of the coefficient-field variables.
The exponents in the first and last blocks are unchanged.
All exponents in the middle block are zero because those indices are outside the image of the injection.
For the denominator in the normalized Jacobian rule, the exponents are increased by one.
The precise product formula is
$$
\prod_i v_i^{\gamma'_i+1}
=\left(\prod_b s_b^{\gamma_b+1}\right)
 \left(\prod_j\xi_j\right)
 \left(\prod_i h_i^{\gamma_i+1}\right),
\qquad v=(s,\xi,h).
$$
In particular the middle block contributes one factor of every $\xi_j$, not a factor of zero degree after normalization.

The determinant transport w671916 is in [P.M97993 158–172](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97993.lean#L158-L172).
The frame $\Delta$ is dual to $(s,\xi,y)$, and $D$ is dual to $y$ over $F$.
For a last-block derivation, compare its restriction along $K\to S$ with the image of the corresponding $D_i$.
Their difference vanishes on all basis coordinates $(s,y)$ of $K/k$.
On $s$ this follows from the dual-frame identities and the fact that $D_i$ kills scalars from $F$.
On $y$ it follows from the dual identities for both frames.
The algebraicity and characteristic-zero uniqueness theorem for derivations therefore makes the difference zero on $K$.
Hence the last-block derivations of $h_i$ are the images of $D_jh_i$.
The first two column blocks of the full Jacobian for $(s,\xi,h)$ are columns of the identity, by duality for $(s,\xi,y)$.
The elementary block determinant lemma w683382 at lines 95–98 removes an identity block with zero lower-left block without changing the determinant of the remaining block.
Apply that lemma first to $s$ and then to $\xi$.
The final block is the coefficientwise image of the Jacobian matrix for $h$.
Commutation of the algebra map with determinants yields
$$
J_\Delta(s,\xi,h)=J_D(h)
$$
with the right-hand side interpreted in $S$.
Thus the determinant needed by the extension rule is nonzero exactly as required in this application.

These are the [denominator and Jacobian lemmas](../Edition/P/AdditionalResults/L/LaurentMonomialsAndFilteredJacobians.lean#L17-L103) and the [support lift and block determinant identity](../Edition/P/AdditionalResults/L/LaurentMonomialsAndFilteredJacobians.lean#L138-L177).

#### The local chart correction

In [P.M37428 86–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37428.lean#L86-L127), v791119 gives the step that increases the first grading.
Let $V$ contain all the $x_i$, with $X\ne0$ in $V$, $Xl\in V$, and $X(lt)\in V$.
The image of $t$ belongs to $\Psi(w,0)$.
Suppose $Xl^Bh_i$ and $Xl^B/h_i$ belong to $V$ for each $i$, and $J_D(h)\ne0$.
Write $\Xi=\prod_j\xi_j$.
For a fixed $\rho$, the input membership is that both $\rho v$ and $\rho\Xi v$ belong to $\Psi(c,d)$ whenever $v\in V^{e+2}$.
The goal for $v\in V^e$ is
$$
\rho\,lt\,\frac{H_D(h)}{\Theta}X^2v\in\Psi(c+1,d).
$$

Scalar multiplication by any image of an element of $F$ preserves each submodule $\Psi(c,d)$.
This observation is used repeatedly because the coefficient-field basis $s$ contributes factors that can be removed or inserted as scalars without any change of indices.
The multiplicative auxiliary induction in P.M37428 92–101 gives
$$
(\rho\Xi)^n\rho\,v'\in\Psi((n+1)c,(n+1)d)
\quad(v'\in V^{(n+1)(e+2)}).
$$
The base case uses the first of the two input memberships.
For a successor, split the larger power into the preceding power and $V^{e+2}$.
Use the second input membership on the final factor.
Multiplying gives the target indices and the additional factor $\rho\Xi$.
Distributivity extends from products to the whole submodule.

Now use the denominator subalgebra with the singleton family $l$ and coordinate $X$.
Every $u$ with $Xl^Bu\in V$ belongs to that subalgebra with power exponent one and denominator index $B$.
The normalized generators $x_i/X$ also belong to it, with power exponent one and denominator index zero.
By w972899 there are numerator and denominator elements in this subalgebra representing $J_D(h)/\Theta$.
The combined tuple $(s,h)$ is a transcendence basis of $K/k$: the basis $s$ is given over $k$ and the basis $h$ follows from w882322 over $F$.
All its entries lie in the subalgebra, since $s_b$ are scalars and $Xl^Bh_i\in V$.
The polynomial denominator-clearing lemma therefore supplies $P\ne0$ over $k$ with $P(s,h)J_D(h)/\Theta$ in the subalgebra.
Choose $\gamma$ in the nonempty support of $P$.
The reciprocal $h_i^{-1}$ also lies in the subalgebra by the membership of $Xl^B/h_i$.
Multiply the cleared element by the product of $h_i^{-(\gamma_i+1)}$ over the local block.
It is still in the subalgebra.
Unpacking its defining membership gives some $n$ and a singleton multi-index $\nu$ such that, with $H=\prod_i h_i^{\gamma_i+1}$,
$$
H^{-1}P(s,h)\frac{J_D(h)}{\Theta}l^{\nu(0)}X^n\in V^n.
$$
The exponent in $H$ includes the extra one from the determinant normalization.
No quantitative bound on $n$ or $\nu(0)$ is claimed at this step.

Transport the polynomial and support exponent to the combined frame using w876644.
Let $s_0=\prod_b s_b$ and $s_1=\prod_b s_b^{\gamma_b+1}$.
Both products are nonzero since the coefficient-field basis is algebraically independent.
Likewise $\Xi\ne0$ because it is a product of basis coordinates of the full frame.
Put $R=\nu(0)+n+1>0$.
The source calls the extension rule with its power parameter equal to $1$, its other exponent equal to $R$, and the element
$$
g_*=s_0\rho\Xi X(lt)Xv.
$$
The first membership required by the rule follows from the second input membership for $\rho\Xi$, since $X(lt)Xv\in V^{e+2}$.
Multiplication by the scalar $s_0$ leaves the indices unchanged.
The congruence is the identity modulo one.

For the second membership, multiply the member obtained from the denominator subalgebra by $(Xl)^{n+1}$, by $X^{2\nu(0)+1}$ and by $v^R$.
The total exponent in the resulting submodule power is
$$
n+(n+1)+(2\nu(0)+1)+eR=R(e+2).
$$
The accumulated multiplier involving $l$ and $X$ simplifies to
$$
l^{\nu(0)}X^n(Xl)^{n+1}X^{2\nu(0)+1}=(lX^2)^R.
$$
Thus the member to which the multiplicative auxiliary induction applies is
$$
H^{-1}P(s,h)\frac{J_D(h)}{\Theta}(lX^2)^R v^R.
$$
Use the auxiliary induction with exponent $R-1$ to multiply this by $(\rho\Xi)^{R-1}\rho$.
Its membership is in $\Psi(Rc,Rd)$.
Since $t\in\Psi(w,0)$, the power lemma w857491 of P.M37428 17–22 gives $t^R\in\Psi(Rw,0)$.
This power lemma uses the unit in bidegree $(0,0)$ for the base case, and the product rule for the successor case.
Multiplication by $t^R$ gives membership in $\Psi(Rc+Rw,Rd)$.
The remaining scalar factor is $s_0^R/s_1$.
It leaves these indices unchanged.
The support-lift identity and determinant-transport identity make the expression exactly the one required by the second hypothesis of the extension rule.
In this rearrangement w447470 at P.M37428 11–14 cancels one factor $\Xi$ using its nonzeroness, leaving $(\rho\Xi)^{R-1}\rho$.
The extension rule then gives $g_*H_\Delta(s,\xi,h)/\Theta$ in $\Psi(c+1,d)$.
The product formula for the normalized determinant cancels $s_0$ and $\Xi$, and its remaining local part is $H_D(h)$.
The resulting expression is the goal $\rho lt H_D(h)X^2v/\Theta$.
This proves the single-chart step with no increase of the second grading.
The nonzero determinant, the two memberships for $\rho,\rho\Xi$, and the particular support exponent are all used in this argument.

See [the local correction theorem](../Edition/P/UniformPoints/B/BigradedBoundsForSubmodulePowers.lean#L91-L132).

#### Iterating the chart step with a fixed second index

The power-containment lemma w719260 in [P.M37428 24–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37428.lean#L24-L79) takes abstract chart steps of the preceding form.
Let $V=\operatorname{span}_F(\operatorname{range}x)$.
For each chart take $L_i\ne0$ such that
$$
X_iL_i^{-m}G\subseteq V.
$$
For any $\rho,c,d,e$ the step says that the pair of memberships for $\rho v,\rho\Xi v$ on $V^{e+2}$ implies $\rho L_i X_i^2v\in\Psi(c+1,d)$ on $V^e$.
There is the chart-power spanning assumption for every exponent $c$.
There is also the uniform first-index membership
$$
a\Xi^B\in\Psi(\lambda W,0)\qquad(0\le B\le W).
$$
The desired conclusion chooses $d$ independently of $J$ and has the form
$$
a^{mJ}G^{WJ}\subseteq\Psi((\lambda+1)mWJ,d),
$$
where the submodule on the left is mapped into $S$.

The source first handles $W=0$.
Then $G^{WJ}$ is the unit submodule, and the hypothesis with $B=0$ places $a$ in $\Psi(0,0)$.
Its power $a^{mJ}$ remains in $\Psi(0,0)$ by the power lemma.
Scalar multiplication covers every element of the unit submodule, so one can take $d=0$.
The subsequent argument uses $W>0$ and does not silently apply an exponent-padding step to the zero case.

Using $x_i\in\Psi(0,1)$ and multiplicative closure, prove by induction on $c$ that the image of $V^c$ lies in $\Psi(0,c)$.
At $c=0$ the unit gives membership of all scalars.
For the successor, the membership of $V$ in $\Psi(0,1)$ follows by span linearity.
The multiplicative closure then supplies the membership of the product submodule.
Since $1$ occurs among the $x_i$, it lies in $V$ and also in each power used later.

The next induction in P.M37428 48–56 iterates the one-chart rule.
Assume the memberships
$$
\rho\Xi^B v\in\Psi(c,d)
\quad(0\le B\le n,\ v\in V^{e+2n}).
$$
Then
$$
\rho(L_i X_i^2)^n v\in\Psi(c+n,d)
\quad(v\in V^e).
$$
For $n=0$ this is the membership with $B=0$.
In the successor case, use the chart step with the multiplier $\rho\Xi^B$ for each $B\le n$.
Its two required hypotheses are supplied by the original memberships with powers $B$ and $B+1$ of $\Xi$.
The exponents $B$ and $B+1$ are within the successor range.
The resulting memberships have one less pair of coordinate factors and first index $c+1$.
Apply the induction hypothesis with multiplier $\rho L_iX_i^2$ and this increased first index.
The ring equality and addition identity put the expression into the stated successor form.

Apply this iteration in $V$ with $n=W$ and with $e$ replaced by $We$.
For every $v\in(V^W)^{e+2}$, suppose $\rho v\in\Psi(c,d)$ with $\rho\in K$.
The relation $(V^W)^{e+2}=V^{We+2W}$ supplies the required coordinate factors for the $W$ iterations.
Multiplying the given membership by $a\Xi^B\in\Psi(\lambda W,0)$ supplies all the powers of $\Xi$ needed by the iteration.
Thus the input first index is $c+\lambda W$.
After $W$ steps it becomes $c+\lambda W+W$.
For $v\in(V^W)^e$ the output is
$$
\rho a L_i^W(X_i^W)^2v\in\Psi(c+\lambda W+W,d).
$$
The second index is still $d$.

The spanning property passes to the powered tuple $X^W$ and the submodule $V^W$.
For a requested $T$, start with the original chart decomposition at $WT$ and its witness exponent $N$.
As $W>0$, $WN\ge N$.
Multiply the original inclusion by the extra power $V^{WN-N}$ and use the power-addition rules.
This gives
$$
(V^W)^{T+N}\subseteq
\operatorname{span}_F\{(X_i^W)^T:i\}\,(V^W)^N.
$$
This is why the original eventual spanning property suffices even though the exponents now have to be multiples of $W$.
Similarly the multiplication $X_i/L_i^m$ carrying $G$ into $V$ implies
$$
(X_i^W/(L_i^W)^m)G^W\subseteq V^W
$$
by the power lemma of P.M80409.

Use the spanning property for $V^W$ at exponent $2m+1$.
It supplies a single $N$.
The initial reserved power $(V^W)^{2m+1+N}$ maps into $\Psi(0,d)$ with $d=W(2m+1+N)$ by the earlier membership of coordinate powers.
This choice depends on the chart data and $m,W$, but not on $J$.
Fix the family $\Phi(c)$ to be the inverse image of $\Psi(c,d)$ under the $F$-linear map $K\to S$.
It is a family of $F$-submodules.
Apply the iteration theorem v537254 of P.M80409 to this family with the following substitutions: the submodules are $V^W,G^W$, chart coordinates $X^W$, multipliers $L^W$, and $E_i=a$ for all charts.
Its parameters are $p=2$, $q=\lambda W+W$, its own parameter $W$ is now $1$, and $r=0$.
The step hypothesis is exactly the $W$-fold chart step just proved.
The numerator condition with $r=0$ has witness $u_i=1\in(V^W)^0$, since $a(X_i^W)^0=a^1\cdot1$.
The reserved exponent in the general lemma is then $2m+1+N$, as chosen.
For the final extra factor in that lemma take $v=1$, admitted because $1\in V$.
Its conclusion for every $J$ becomes
$$
a^{mJ}G^{WJ}\subseteq\Psi((\lambda W+W)mJ,d).
$$
The first index equals $(\lambda+1)mWJ$ by distributivity.
This proves the required uniform containment with one fixed second index.
In particular the $W$ used in the chart iteration has already been absorbed into the powered submodules before the application of v537254; it is not inserted a second time into that lemma.

The reading counterpart is [exists_uniform_bigraded_power_containment](../Edition/P/UniformPoints/B/BigradedBoundsForSubmodulePowers.lean#L29-L84).

#### The reduction from the local chart alternatives

The final reduction v044035 is in [P.M37428 128–162](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37428.lean#L128-L162).
Use $G=\operatorname{span}_F(\{1\}\cup\operatorname{range}u)$, where $u$ is the tuple of target generators.
The chart-power spanning condition is given.
The prescribed elements $b_i$ map into $\Psi(w,0)$.
The hypothesis w345090 ([P.M43977 38–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43977.lean#L38-L39)) assumes $a\ne0$ and the required monomial membership for every exponent tuple $\gamma$ bounded coordinatewise by $W$.
First construct a nonzero multiplier $L_i$ on each chart with the two properties required by w719260.

For any $z\in A_i$, the element $X_i z$ belongs to $V$.
Indeed $z=x_j/X_i$ for some $j$, and cancellation uses $X_i\ne0$.
If the target generators already lie in $A_i$, choose $L_i=1$.
Then multiplication by $X_i/L_i^m$ carries each target generator into $V$.
For the generator $1$ this uses $X_i\in V$.
The chart step in this case is multiplication of $v$ by $X_i^2$ followed by increasing the first index with $1\in\Psi(1,0)$.
The product $X_i^2v$ lies in $V^{e+2}$, so the first input membership alone suffices.
This handles the first alternative without requiring any determinant data.

In the other alternative, take the witnesses $\epsilon,l,h,B$ from the normalized chart condition.
The proof expresses $\epsilon=lt$ with $t\ne0$ and $t\in\Psi(w',0)$ for some $w'$.
When $\epsilon=l$, take $t=1$ and $w'=0$.
The nonzero condition and membership follow from the unit, and $X_i\epsilon\in V$ follows from $l\in A_i$.
When $\epsilon=1$, take $t=l^{-1}$ and $w'=w$.
Here $lt=1$ by $l\ne0$, and the membership of $t$ follows because $l^{-1}$ is one of the prescribed $b_j$.
In this branch $X_i\epsilon=X_i\in V$.
Thus both cases give the input $X_i(lt)\in V$ of the local correction lemma.
The memberships of $X_i l$, $X_i l^B h_j$ and $X_i l^B/h_j$ follow by multiplying the corresponding chart elements by $X_i$.
The correction multiplier is
$$
L_i=lt\,H_D(h)/\Theta.
$$
It is nonzero since $l,t,\Theta$ and the determinant are nonzero, and the entries of $h$ are nonzero by the Jacobian basis lemma.
The local correction v791119 supplies the desired step with $L_i$.
The hypothesis about the scaled target generators places $X_i a'/L_i^m$ in $V$ for every $a'\in\{1\}\cup\operatorname{range}u$.
Extend this property from the generating set to $G$ using the $F$-linear multiplication by $X_i/L_i^m$.
This proves the second requirement of w719260 in either chart alternative.

The power-containment lemma needs $a\Xi^B\in\Psi(\lambda W,0)$ for $B\le W$.
Use the given monomial membership with the constant exponent function $\gamma_j=B$.
The product of the $B$th powers is $(\prod_j\xi_j)^B$.
No stronger bound on general polynomials in the $\xi_j$ is needed.
All hypotheses of w719260 now hold, and its conclusion is exactly the required inclusion for the powers of $G$.

Finally w072863 in P.M81563 8–14 unpacks the chart-family witness, the bigraded system and the bounded monomial condition in w981201.
It equips $K$ with the algebra structure obtained by composing the maps from the fixed algebraic-number base through $F$ to $K$.
The two scalar-tower equalities follow from the given tower through $F$.
It then calls v044035 with the three unit and generator memberships, the product rule, the extension rule, the chart data, and the monomial part of the bounded-monomial hypothesis.
The nonzero parameter $\Theta$ is the one already assumed in the statement.
The reduction uses only the membership component of w345090 (w959335.2 in [P.M81563 13–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81563.lean#L13-L14)).
The output, with its second index chosen before $J$, is the stated w981201.

See [reduction_main](../Edition/P/UniformPoints/B/BigradedBoundsForSubmodulePowers.lean#L133-L167) and [bigraded_power_criterion](../Edition/P/UniformPoints/B/BigradedPowerCriterion.lean#L13-L19).
The chart construction and the proof of the abstract extension rule are distinct earlier inputs.
The argument here uses those exact interfaces rather than replacing them with new valuation inequalities.

### Why sections of a sufficiently large degree generate the field

The bound on the degree of a basis witness must be followed by a separate generation argument.
Here we trace that argument, w026154 in [P.M61470 121–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L121-L121), proved by w323042 in [P.M09405 84–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09405.lean#L84-L103).
The proof of w323042 takes six inputs. These are lim, rel, w681056, w846000, w605964 and w015025 in P.M09405 line 84.
Its central step proves spanning over a rational function subfield.
The proof uses the finite reduction submodule input and the change of the derivation frame.
Write $n$ for the cardinality of the derivation index set, $k$ for the base field and $K$ for the function field.
In this step $k$ is a finitely generated extension of the algebraic-number field $\overline{\mathbb Q}$.
The notation $H_z(O)$ denotes the source's multiplicative valuation height of the tuple $z$, including one.
For a degree $j$, let $R_j$ denote the space w608293 of weighted sections for the fixed derivations $D$ and weight function $\mu$.
The large-degree theorem assumes all weights positive and a witness at a positive degree $l$:
$$
y\text{ is a transcendence basis over }k,\qquad
g\ne0,\qquad g,\ gy_i\in R_l.
$$
Its conclusion is generation by ratios of members of $R_m$ for every
$m\ge(n+2)(l+1)^2$.
In particular it requires neither that $K=k(y)$ nor that $y$ be the original duality basis of $D$.

#### The product rules for the controlled section spaces

Use $A_D(j,\gamma,x)$ as shorthand for the predicate w141995 with the fixed weight $\mu$ and value-group factor $\gamma(O)$.
This means that at each relative discrete valuation ring and each uniformizer, the twisted element $x\pi^{j-\lceil j/\mu(O)\rceil}$ satisfies the local determinant bound of degree $j$ with factor $\gamma(O)$.
The notation records the factor separately from the natural-number weight function.
The scalar multiplication lemma w124429 in [P.M00395 10–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00395.lean#L10-L11) permits multiplication by an element $a$ provided $v_O(a)\gamma(O)\le\gamma'(O)$ at every relevant valuation.
The uniformizer twist is unaffected by this multiplication.
The lemma w586492 (line 13) establishes $A_D(0,1,1)$ by the degree-zero local condition.
This supplies the multiplicative unit at degree zero.

Given a family $g a$ with factor one at degree $j$ for $a\in\{1,y_i\}$, the lemma low (lines 15–19) produces
$$
A_D(j,H_y^{-1},g).
$$
For each valuation choose an element $\beta$ of that finite family of coordinates together with one, with $v_O(\beta)=H_y(O)$ and $\beta\ne0$.
Apply the local bound to $g\beta$.
Multiplication by $\beta^{-1}$ changes the value-group factor from one to $H_y(O)^{-1}$.
After cancellation, the controlled element is precisely the twisted version of $g$.
The choice of $\beta$ is made locally and does not change the common element $g$.

The product lemma w242624, [P.M00395 24–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00395.lean#L24-L30), is the product clause of the control-assignment theorem.
From $A_D(j,\gamma,x)$ and $A_D(j',\gamma',x')$ it gives
$A_D(j+j',\gamma\gamma',xx')$.
The power lemma w425095 applies this repeatedly:
$$
A_D(j,\gamma,x)\Longrightarrow A_D(jr,\gamma^r,x^r).
$$
At exponent zero this uses w586492, and at the successor step it uses the product rule with the previous power.
Both the degree and the value-group factor have their exact stated changes.
The section-properties input identifies membership of $R_j$ with $A_D(j,1,-)$.
The product argument in [P.M88647 9–13](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88647.lean#L9-L13) proves
$$
R_a R_b\subseteq R_{a+b}.
$$
Check products of individual members, then use the span characterization of the submodule product.
Separately, $1\in R_0$ follows from the degree-zero section in [P.M00395 line 13](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00395.lean#L13) and the membership argument in P.M09405 line 94.
This supplies the graded multiplication used in the ratio argument below.
It does not assert that a positive-degree section space is itself closed under multiplication.

#### The finite reduction submodule spans over the coordinate field

The spanning step [P.M09405 12–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09405.lean#L12-L43) starts with a derivation frame dual to a transcendence basis $z$ and a nonzero element $g$ satisfying
$$
A_D(j,H_z^{-(n+1)},g^{n+1}).
$$
The aim is that the $k(z)$-linear span of all factor-one controlled elements of degree $j+1$ is $K$.
For the proof set $E=k(z)$ and $\omega=g^{n+1}$.
Choose a finite transcendence basis $t$ of $k$ over $\overline{\mathbb Q}$, indexed by $\tau$.
The combined tuple $Z$ indexed by $\tau\sqcup\sigma$ in $E$ is a transcendence basis over $\overline{\mathbb Q}$.
Its left coordinates are the images of $t$ and its right coordinates map to $z$ in $K$.
The finitely generated extension predicates for $E$ and $K$ over $\overline{\mathbb Q}$ follow by the tower property.
The source obtains the required reduction-model instances for these two fields.
It chooses dual derivations $D_0$ on $E$ and $D_1$ on $K$ for the combined basis.
The restriction of the comparison of derivation frames along the right index embedding gives a local equivalence of bounds for $D$ over $k$ and $D_1$ over $\overline{\mathbb Q}$.
For the left coordinates the comparison uses membership in the image of $k$; the right coordinates are exactly the selected $z$.
Only the second, local-equivalence part of the comparison input rel is used here.

Because $K/E$ is algebraic and finitely generated, choose a finite $E$-basis $(b_i)$ of $K$.
The input w681056 for this algebraic tuple supplies $d\ne0$ and an exponent $L$ such that
$$
v_O(d)H_b(O)\le H_z(O)^L
$$
at every valuation subring containing the image of $k$.
The scaled basis $(d b_i)$ still spans $K$ over $E$ because multiplication by $d$ is an invertible $E$-linear map.
Set $s=L+1>0$.
The finite submodule $G$ over $\overline{\mathbb Q}$ is the span of the family
$$
\omega^s\prod_{i\in\tau\sqcup\sigma}Z_i^{\alpha_i}\,u,
\qquad 0\le\alpha_i\le s,\quad u\in\{1\}\cup\{d b_i\}.
$$
The displayed $Z_i$ are mapped into $K$ when forming this expression.
The other finite submodule, denoted here by $J$, is the span of the singleton $\omega$.
Finite generation of $G$ follows from the finite exponent box and finite basis index set.
Finite generation of $J$ follows from its single generator.

The reduction-model existence theorem supplies a valuation family and its reduction compatibility.
Apply the input lim to $G,J$ with exponent parameters $s,1$ and frame $D_1$.
It returns a finitely generated submodule $M$ over $\overline{\mathbb Q}$.
Its reduction property is w767388 with index set $\{1\}$ and companion submodule $J$.
Its local lifting conclusion is used later to bound each element of $M$ at degree $j+1$.
First, the lemma w018907 shows that $\operatorname{span}_E M=K$.
This is a statement about $E$-linear span, not about the field generated by $M$ alone.

The proof of w018907 in [P.M38057 22–62](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M38057.lean#L22-L62) explains the role of the exponent box.
In the general statement the scaled basis is a finite family $\eta_i$ spanning $K$ over $E$.
The element $\omega$ is nonzero and belongs to the companion submodule.
The initial submodule contains $\omega^s Z^\alpha$ and $\omega^s Z^\alpha\eta_i$ for all $\alpha_i\le s$.
A prime $p\equiv1\bmod s$ can be selected from a frequently occurring set of primes on which the finitely many reduction requirements hold eventually.
Those requirements include compatible reductions of both fields, the spanning family, the two derivation frames, and the finite submodules.
They also include integrality of the specified elements and nonvanishing of the reduction of $\omega$.
The positive integer $s$ is essential in the prime-congruence step.
Since $p\ge2$, writing $p-1$ as a multiple of $s$ yields $p=s(q+1)+1$ for some natural number $q$.

The two reduced derivation frames give Cartier operators on the two residue fields through the input w023119.
In the spanning criterion w395834 ([P.M00686 26–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00686.lean#L26-L28)), the reduced coordinate monomials with each exponent below $p$ span the smaller residue field over its $p$-th powers.
On the larger residue field the additive operator satisfies $C(a^p b)=aC(b)$ and takes some element to $1$. These are the inputs used in P.M38057 lines 42–46.
The image of the original spanning family still spans the larger residue field, by the chosen span-compatibility condition.
Indeed, reducing the original equality of the span with top gives the full residue span, using surjectivity of the residue map.
The monomial compatibility lemma w960845, [P.M38057 16–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M38057.lean#L16-L20), rewrites reductions of integral products as products of reductions.
It does so using the residue homomorphism on elements with their valuation-ring membership proofs.
Thus the reduction of $G$ contains
$\overline\omega^s\overline Z^\alpha$ and
$\overline\omega^s\overline Z^\alpha\overline\eta_i$.
The product-span lemma w883369 uses $q+1$ factors of those box elements to reach the exponents bounded by $p-1=s(q+1)$.
The additional companion factor is the reduction of $\omega$ from $J$.
The reduction property of $M$ applies to the Cartier image of that product.
The common nonzero factor in the Cartier spanning criterion is
$$
(\overline\omega^s)^{q+1}\overline\omega .
$$
Its nonvanishing follows from the chosen good reduction of $\omega$.
The two residue-field embeddings agree on reduced coordinates; the final product identity in lines 59–61 rewrites the monomials with these embeddings.
Hence the Cartier images required for the spanning criterion are in the residue span of $M$.
The resulting full residue-span inclusion is transferred back using the span-comparison implication w105579.2.2 chosen at the same prime.
This proves $\operatorname{span}_E M=K$.
The proof uses the reduction-model and Cartier spanning inputs, rather than an arbitrary reduction of a characteristic-zero linear dependence.

#### The two valuation branches for the lifted submodule

It remains to verify that every $x\in M$ is a factor-one controlled element at degree $j+1$.
This is [P.M09405 44–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09405.lean#L44-L82).
Fix a relative discrete valuation ring $O$ of $K$ over $k$ and a uniformizer $\pi$.
The same ring is relative over $\overline{\mathbb Q}$ by restriction of scalars.
Write $H=H_z(O)\ge1$ and
$$
e=j+1-\lceil(j+1)/\mu(O)\rceil,\qquad
\beta=(\pi^e)^{-1}.
$$
The uniformizer is nonzero, so $\beta\ne0$.
The ceiling-division lemmas w419307 and w799273 give
$j-\lceil j/\mu(O)\rceil\le e$,
including the source's natural-number division convention.
Since $0<v_O(\pi)<1$, the inverse of the old twist has valuation at most $v_O(\beta)$.
Starting with the hypothesized control of $\omega$, transfer to the $D_1$ frame and multiply by the inverse of the old twist.
The result is a local determinant bound for $\omega$ itself of degree $j$, with factor $v_O(\beta)H^{-(n+1)}$.
Taking its $s$th power gives a bound for $\omega^s$ of degree $sj$ with factor $v_O(\beta)^s H^{-(n+1)s}$.

Now estimate each generator of $G$.
The $\tau$-coordinates of $Z$ come from $k$ and have valuation at most one.
Each of the $n$ remaining coordinates has valuation at most $H$, with exponent at most $s$.
The option factor $u=1$ has valuation one, bounded by $H^L$.
For $u=d b_i$ the uniform algebraic-tuple estimate also gives valuation at most $H^L$.
Consequently the factor remaining after multiplication is at most
$$
v_O(\beta)^s H^{-(n+1)s}H^{ns}H^L
=v_O(\beta)^s H^{-1}.
$$
Here the equality of exponents uses $s=L+1$.
Closure under the $\overline{\mathbb Q}$-submodule operations extends this estimate to all of $G$, as in lines 58–69.
The local lifting part of lim requires one of two alternatives.
If $H>1$, this factor is strictly below $v_O(\beta)^s$.
Positivity of $v_O(\beta)$ justifies the strict inequality after multiplication.
It is exactly the first alternative of the lifting theorem, with degree parameter $j$.

If $H=1$, the strict estimate cannot be used.
The bound for $G$ now gives the non-strict threshold $v_O(\beta)^s$.
The second alternative also requires a bound for the companion submodule $J$ at degree $j+1$ with factor $v_O(\beta)$, because its exponent parameter is one.
All coordinates of $z$ lie in $O$ when $H=1$.
The determinant of $D_i(z_j)$ is one by duality.
The tuple $z$ therefore witnesses the degree-one local bound for the element one, with factor one.
Transfer it to the $D_1$ frame.
Multiply the degree-$j$ bound for $\omega$ by this degree-one bound.
With $H=1$, the inverse-height factor disappears and the resulting bound has degree $j+1$ and factor $v_O(\beta)$.
Closure under the submodule operations extends it from $\omega$ to $J$.
This supplies exactly the second alternative of lim.
In either case, the local lifting conclusion gives the degree-$(j+1)$ determinant bound for $x$ with factor $v_O(\beta)$ in the $D_1$ frame.
Multiplication by $\pi^e$ cancels that factor, since $\beta\pi^e=1$.
Transfer back to the original derivation frame to obtain $A_D(j+1,1,x)$.
Since $O,\pi$ were arbitrary, every member of $M$ satisfies the desired predicate.
Combining this inclusion with the full $E$-span of $M$ proves the spanning theorem w285444.

#### Change the dual basis to the witness basis

The witness of large-degree generation need not use the basis $z$ dual to $D$.
The source obtains a new frame $D'$ dual to $y$ in [P.M09405 84–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09405.lean#L84-L98).
The last weighted-section-properties clause supplies a nonzero factor $c$ with the change-of-frame equivalence
$$
A_{D'}(a,\gamma,xc^a)\ \Longleftrightarrow\
A_D(a,\gamma,x).
$$
The equivalence follows at every valuation and uniformizer from the corresponding local determinant comparison; the twist commutes with the factor $c^a$.
The lemma low converts the original basis witness into $A_D(l,H_y^{-1},g)$.
Apply the change-of-frame equivalence at degree $l$ to obtain the same control for $g c^l$ in the new frame.
Its nonvanishing follows from $g,c\ne0$.
Raise it to the power $n+1$ using w425095.
The degree is now $l(n+1)$ and the factor is $H_y^{-(n+1)}$.
The spanning theorem with frame $D'$ and coordinate field $k(y)$ applies.
It yields a full $k(y)$-span of the controlled elements of degree
$$
a_0=(n+1)l+1.
$$
To recover the corresponding statement for $D$, multiply each generator by $c^{-a_0}$.
The change-of-frame equivalence puts the resulting elements in $R_{a_0}$.
The source implements this by an inclusion of submodules into the inverse image under the $k(y)$-linear multiplication map by $c^{-a_0}$.
That map is invertible.
For any $x\in K$, apply the full-span statement for $D'$ to $xc^{a_0}$ and then apply the inclusion.
The image is $x$, since $c^{a_0}\ne0$.
Thus
$$
\operatorname{span}_{k(y)}R_{a_0}=K.
$$

#### Passing from a full linear span to ratios at one fixed degree

The remaining lemma w865349 in [P.M32187 33–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32187.lean#L33-L52) is purely algebraic.
Let $(R_j)$ be submodules with $1\in R_0$ and $R_a R_b\subseteq R_{a+b}$.
Suppose $l>0$, $g\ne0$, $g,y_i g\in R_l$ and the $k(y)$-span of $R_A$ is $K$, where $A=c_0l+1$ for a natural number $c_0$.
The hypothesis on the desired degree $m$ is
$$
A+l+lA\le m.
$$
The degree decomposition lemma v578396 in [P.M32187 23–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32187.lean#L23-L31) uses the congruence $A\equiv1\bmod l$.
Write $r=m-A-l$, so $r\ge lA$.
Then $\lfloor r/l\rfloor\ge A$ and $b=r\bmod l<l$.
In particular $c_0 b\le\lfloor r/l\rfloor$.
Choose $a=\lfloor r/l\rfloor-c_0 b$.
The division algorithm gives $r=al+bA$, hence
$$
m=A+l+al+bA.
$$
This proof supplies nonnegative exponents without assuming that $R_j$ increases with $j$.

The product and unit properties imply that a power $x^i$ of an element in $R_j$ belongs to $R_{ij}$ by induction on $i$.
Full spanning gives some $h\in R_A$ with $h\ne0$; otherwise the span would be bottom.
Define $t=g^a h^b$.
Then $t\ne0$ and $t\in R_{al+bA}$.
The products $hgt$, $h(y_i g)t$, and $ugt$ for $u\in R_A$ all belong to $R_m$.
The denominator $hgt$ is nonzero.
Consequently the field of ratios of members of $R_m$ contains
$$
y_i=\frac{h(y_i g)t}{hgt},\qquad
\frac{u}{h}=\frac{ugt}{hgt}.
$$
It contains the whole coordinate field $k(y)$.
The span lemma w972899 in [P.M32187 15–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32187.lean#L15-L21) says that if a field contains the scalar field and all ratios $u/h$ of a spanning set, it contains $x/h$ for every $x$ in the span.
The proof is induction on span membership: the zero and sum cases use division distributing over addition, and scalar multiplication uses membership of the scalar.
Because the span is all of $K$, apply the lemma to $xh$ for any $x\in K$.
Cancellation of $h$ gives $x$ in the ratio field.
The ratio field is therefore top.

Finally return to w323042 in P.M09405 94–103.
Use the graded multiplication lemma and the degree-zero unit with $c_0=n+1$ and $A=(n+1)l+1$.
The full-span hypothesis is the one just obtained by changing the derivation frame back.
The original bound $m\ge(n+2)(l+1)^2$ implies the required degree inequality:
$$
A+l+lA=(n+1)l^2+(n+3)l+1
\le(n+2)(l+1)^2 .
$$
The difference is $l^2+(n+1)l+n+1$, a nonnegative natural-number expression.
This completes the proof of w026154 for the original section spaces.
The conclusion is at the specified degree $m$, not merely at some larger multiple of the witness degree.
It is the large-degree input used in the controlled-ratio generation proof.
The numerical dimension bound on the witness degree is logically separate from this argument.

See [weighted control](../Edition/P/UniformPoints/W/WeightedControlAndCommonDenominators.lean#L15-L35),
[the section product lemma](../Edition/P/UniformPoints/W/WeightedSectionProductsAndGrowth.lean#L14-L18),
[the residue spanning theorem](../Edition/P/AdditionalResults/I/IntegralReductionOfMonomials.lean#L21-L67),
[the next-degree spanning and generation theorem](../Edition/P/UniformPoints/L/LargeDegreeWeightedSectionGeneration.lean#L17-L108),
and [the fixed-degree ratio lemma](../Edition/P/AdditionalResults/R/RatioGenerationFromDominantElements.lean#L21-L58).

### From unit polynomial evaluations to adapted bases

The valuation condition used in the height argument is obtained by [P.M68881 13–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L13-L47) (original `w982965`, reading `adapted_of_unit_polynomial_evaluations`) and [67–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L67-L73) (original `w331963`). Let $K/k$ be a field extension with a transcendence basis $z$ of size $n$, and let $O$ be a valuation subring of $K$ with multiplicative valuation $v$. Suppose $w$ is a tuple of length $r$ with $n\le r+1$, and that

$$
v(P(w))=1\qquad(0\ne P\in k[X_1,\ldots,X_r]).
$$

The first lemma takes a nonzero $\pi\in K$ with $v(\pi)<1$. It proves that the tuple $(\pi,w)$ is a transcendence basis adapted to $O$, with distinguished index `none`. The definition [P.M32657 22–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L22-L23) (original `w220459`) requires valuation strictly less than one at that index and valuation one for every nonzero polynomial not involving it. It does not require $\pi$ to be a uniformizer.

First, $w$ is algebraically independent. A nonzero polynomial relation would force $v(P(w))=0$, contradicting the hypothesis $v(P(w))=1$ (lines 16–20). Every element of the algebra $A=k[w]$ is a polynomial evaluation. Thus $A\subseteq O$ and each nonzero element of $A$ has valuation one. Suppose $\pi$ were algebraic over $A$. The lemma used in lines 22–23 supplies $c\in A\setminus\{0\}$ and $t\in A[\pi]$ with $c=\pi t$ in $K$. The proof verifies $A[\pi]\subseteq O$ by induction over the adjoining operations, using $v(\pi)<1$ and the polynomial representation of elements of $A$ (lines 24–35). Consequently

$$
1=v(c)=v(\pi)v(t)\le v(\pi)<1,
$$

a contradiction. Therefore $\pi$ is transcendental over $A$. The algebraicity witness in line 22 need not be an integrality witness. The option-indexed tuple is now algebraically independent and, since $n\le r+1$, is a transcendence basis. To verify the remaining adaptedness condition, a polynomial avoiding `none` is renamed from the variables indexed by $\operatorname{Fin}(r)$. The polynomial before renaming is nonzero, and renaming preserves its evaluation (lines 40–47).

For the second lemma assume in addition characteristic zero, finite generation of $K/k$, and $O\ne K$. Choose $a\notin O$. It is nonzero and $v(a)>1$, so $\pi=a^{-1}$ has $v(\pi)<1$. Apply the preceding lemma and then the earlier adapted-basis input [P.M32657 44–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L44-L47) (original `w866873`). Its first conclusion, `RelativeDerivation k O`, says that $O$ is a discrete valuation ring containing the image of $k$. This is how P.M29257 obtains the valuation condition before using the unit-coordinate regular quotient. The earlier theorem thus supplies discreteness even though the initial valuation subring was arbitrary.

### Packaging the dual derivations as a basis

The other auxiliary step is [P.M68881 74–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L74-L86) (original `w257994`, reading `exists_basis_eq_derivations`). Assume characteristic zero. The frame hypothesis [P.M32657 11–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L11-L14) supplies finite generation, the transcendence basis $z$ and dual derivations $D_i(z_j)=\delta_{ij}$. To prove linear independence over $K$, evaluate a relation $\sum_i c_iD_i=0$ at $z_j$, giving $c_j=0$. To prove spanning, apply the earlier derivation expansion (`v113546`) with the identity algebra map. For any $k$-derivation $\delta:K\to K$ and every $a\in K$,

$$
\delta(a)=\sum_i\delta(z_i)D_i(a).
$$

The source first checks evaluation of a finite sum of scaled derivations by induction on the finite set (lines 76–79), then uses the expansion and extensionality of derivations to identify $\delta$ with $\sum_i\delta(z_i)D_i$. The basis constructed from independence and spanning has $D_i$ as its $i$th basis vector. These equalities are needed when the projective height estimate uses the determinant in its chosen derivation basis. See [the reading lemmas](../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L18-L91).

### Finite logarithmic Jacobian witnesses and homogeneous derivative estimates

The local derivative argument supplies a finite family of tuples that works for every relevant valuation subring.
The choice from that family can depend on the valuation and on the nonzero element whose logarithmic derivatives are being estimated.
It is not necessary to choose one tuple of local coordinates valid at every place.
The two consecutive modules are P.M43443 and P.M55993.
The first proves a derivative-control statement on a subfield stable under the given derivations.
The second applies that statement to affine charts of a cone and compares the resulting determinants.
These estimates do not yet give an arithmetic bound for the size of the finite family.

#### Recursive control of iterated derivatives

In [P.M43443 13–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L13-L83), let $D_i$ be derivations of a field $\Omega$ over $k$, $O$ a valuation subring of $\Omega$, and $v$ its multiplicative valuation.
For $r,\lambda$ in the value group with zero, the predicate w488775, reading Control, is defined recursively:
$$
\begin{aligned}
C_0(\lambda,x)&\Longleftrightarrow v(x)\le\lambda,\\
C_{m+1}(\lambda,x)&\Longleftrightarrow v(x)\le\lambda
\ \land\ \forall i,\ C_m(r\lambda,D_i x).
\end{aligned}
$$
The parameter $r$ is fixed in this notation.
In particular $C_m$ always includes the estimate on the element itself.
The lemma w488775.mono increases the bound $\lambda$ by induction on $m$, using monotonicity of multiplication by $r$ in the value group.
The lemma w488775.v771214 decreases the depth $m+1$ to $m$, by induction at every derivative branch.
The zero element satisfies every such bound, because its valuation is zero and all its derivatives are zero.

For two elements with the same bound $\lambda$, the ultrametric inequality gives that bound for their sum.
At positive depth the derivatives of the sum satisfy the recursive hypothesis by additivity.
The same induction proves preservation by negation, using $v(-x)=v(x)$.
Finite sums therefore retain the common bound, not a bound multiplied by the number of summands.
The proof uses the zero-element lemma for the empty sum.

For multiplication, if $C_m(\lambda,x)$ and $C_m(\mu,y)$ then $C_m(\lambda\mu,xy)$.
At depth zero this is the valuation product rule.
At depth $m+1$ apply Leibniz:
$$
D_i(xy)=xD_i y+yD_i x.
$$
The undifferentiated factors have depth-$m$ bounds $\lambda,\mu$ by the preceding weakening lemma.
The differentiated factors have bounds $r\lambda,r\mu$ at depth $m$.
Both products on the right therefore satisfy the bound $r\lambda\mu$ by the induction hypothesis.
Additivity of the recursive bound proves the successor step.
No binomial coefficients have to be estimated.

If $x\in O$ and every $D_i x=0$, then $C_m(1,x)$ for every $m$.
If instead every $D_i x$ is zero or one, the same result holds provided $r\ge1$.
Indeed the first derivatives are constants satisfying the bound one at every remaining depth.
Increasing that bound to $r$ verifies the recursive condition.
This is the coordinate version w488775.v724479.

Write $D_\ell x$ for w107538, where $\ell$ is a finite list of derivation indices.
The identity for appending a final index is $D_{\ell+[i]}x=D_\ell(D_i x)$.
Thus the rightmost derivative acts first.
The equivalence w507898 is
$$
C_m(\lambda,x)
\quad\Longleftrightarrow\quad
v(D_\ell x)\le r^{|\ell|}\lambda
\quad\text{for every list }\ell\text{ with }|\ell|\le m.
$$
At depth zero the only list is empty.
For the forward successor implication, decompose a nonempty list by its final index and apply the depth-$m$ bound for that derivative.
The factor $r$ in its bound combines with the power from the shorter list.
For the reverse implication, the empty list gives $v(x)\le\lambda$; append each index to all lists of length at most $m$ to obtain the recursive derivative conditions.
The proof does not interchange derivations or assume they commute.
See [reading Control](../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L18-L88).
The next lemma w456248 in [P.M43443 84–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L84-L85) uses the nonvanishing of $y$ to identify $v(x)\le v(y)$ with $x/y\in O$.
It is this comparison, not division by arbitrary elements of the valuation subring, that will allow determinant ratios into a ring.

#### Extending derivative membership through algebraic extensions

Let $R$ be a field of characteristic zero, let $E/R$ be an intermediate field of $\Omega/R$, and let $S\subseteq E$.
For an $R$-derivation $D$ of $\Omega$ and an $E$-linear subspace $V\subseteq\Omega$, assume $D(s)\in V$ for all $s\in S$.
The theorem w088531 in [P.M43443 93–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L93-L133) proves $D(a)\in V$ for any $a\in E$ algebraic over $R(S)$.
First extend membership of the derivatives from $S$ to every element of $R(S)$ by induction on field generation.
The derivative of a base scalar is zero.
The additive and multiplicative cases use that $V$ is closed under sums and multiplication by members of $E$.
For an inverse the formula is $D(x^{-1})=-x^{-2}D(x)$.
All scalar factors here belong to $E$.

For a polynomial $p(T)$ over $R(S)$, its evaluation $p(a)$ belongs to $E$.
The induction on polynomials proves
$$
D(p(a))-p'(a)D(a)\in V.
$$
For a monomial $cT^j$, subtracting the ordinary formal-derivative term leaves $a^jD(c)$.
That belongs to $V$ by the field-generation step.
For a sum, both differences add.
Take $p$ to be the minimal polynomial of $a$ over $R(S)$.
Its evaluation is zero, and characteristic zero makes the irreducible polynomial separable.
Hence $p'(a)\ne0$.
The inverse of $p'(a)$ belongs to $E$, so multiplying the preceding relation by it, with the appropriate sign, gives $D(a)\in V$.
In particular the argument works for $V=E\cdot1$ and for $V=0$.
It requires algebraicity of the individual element over the generated field; it does not assume $D(E)\subseteq E$ in advance.
See [reading derivation_mem_supported](../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L98-L138).

#### Logarithmic determinants and the Cramer identity

For derivations $D_1,\ldots,D_n$ and an $n$-tuple $u$, define
$$
J_D(u)=\det M,\qquad M_{ai}=\frac{D_a u_i}{u_i}.
$$
This is w527511 in [P.M43443 91–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L91-L92).
Fix coordinates $y_b$ with $D_a y_b=\delta_{ab}$ and suppose $J_D(u)\ne0$.
Let $B$ be a subring of $\Omega$ and $S$ a set containing all the $y_b$, with each $y_b$ also in $B$.
The hypothesis of w790112 in [P.M43443 135–177](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L135-L177) is that
$$
q_i(g):=\frac{J_D(u[i\leftarrow g])}{J_D(u)}\in B
\qquad(g\in S).
$$
Here the tuple is changed in just its $i$th coordinate, so the logarithmic derivative matrix has its $i$th column replaced by $(D_a g/g)_a$.
Cramer's rule gives
$$
\sum_i M_{ai}q_i(g)=D_a g/g.
$$
The proof identifies the Cramer determinants with the updated-tuple determinants column by column, and cancels the nonzero determinant of $M$.
The coordinates $y_b$ are nonzero, since otherwise $D_b y_b=1$ would be impossible.
Form the matrix $N$ over $B$ with entries $N_{ib}=q_i(y_b)y_b$.
These entries lie in $B$ by hypothesis and multiplication.
After including $N$ into $\Omega$, the Cramer identity gives
$$
(MN)_{ab}=(D_a y_b/y_b)y_b=\delta_{ab}.
$$
Taking determinants yields $\det N=J_D(u)^{-1}$ in $\Omega$.
Since $N$ is a matrix over $B$, this proves $J_D(u)^{-1}\in B$.
Multiplying $MN=1$ by the adjugate of $N$ gives $M\det N=\operatorname{adj}(N)$.
Every entry of the adjugate belongs to $B$, so $J_D(u)^{-1}M_{ai}\in B$.
Multiplying the original Cramer identity by $J_D(u)^{-1}$ and using $q_i(g)\in B$ now gives
$$
J_D(u)^{-1}\frac{D_a g}{g}\in B.
$$
The conclusion is valid for the full specified set $S$; $g\ne0$ is not an additional hypothesis in this matrix lemma, since the field's division operation is defined at zero.
The later estimate for a relative derivative bound will separately require its distinguished element to be nonzero.
See [reading log_jacobian_inv_and_deriv_mem](../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L140-L182).

#### Controlling derivatives along an increasing sequence of subrings

The input of w393119 in [P.M43443 179–213](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L179-L213) consists of monotone subrings $B_a\subseteq O$, a family $J_a$, a value-group element $\rho\ge1$, a natural number $N$, and a nonzero $\beta\in\Omega$.
For $a<N$, assume $J_a\ne0$, $J_a^{-1}\in B_{a+1}$, $v(J_a)\le\rho$, and
$$
J_a^{-1}D_i g\in B_{a+1}\quad(g\in B_a),\qquad
J_a^{-1}(D_i\beta/\beta)\in B_{a+1}.
$$
The claimed estimates for $|\ell|\le N$ are
$$
v(D_\ell g)\le \rho^{2|\ell|}\quad(g\in B_0),
\qquad
v(D_\ell\beta)\le\rho^{2|\ell|}v(\beta).
$$
The induction uses the recursive predicate with $r=\rho^2$.
More precisely, for $a+m\le N$, it simultaneously establishes depth-$m$ bounds
$$
\begin{array}{ll}
C_m(1,g)&(g\in B_a),\\
C_m(\rho,J_j)&(j<a),\\
C_m(v(\beta),\beta).&
\end{array}
$$
At $m=0$ these are the hypotheses $B_a\subseteq O$, $v(J_j)\le\rho$, and reflexivity for $\beta$.
For the successor step use the induction statement at $a+1$.
If $g\in B_a$, write $D_i g=J_a(J_a^{-1}D_i g)$.
The two factors have depth-$m$ bounds $\rho$ and one, respectively.
Their product has bound $\rho$, which is at most $\rho^2$.
For $j<a$, the inverse $J_j^{-1}$ lies in $B_{j+1}\subseteq B_a$.
Its derivative thus has the depth-$m$ bound $\rho$ just proved.
The identity
$$
D_i J_j=-J_j^2 D_i(J_j^{-1})
$$
and the induction bounds for the two factors $J_j$ give the bound $\rho^3$.
This is exactly $r\rho$.
Finally write $D_i\beta=J_a(J_a^{-1}D_i\beta/\beta)\beta$.
The three depth-$m$ bounds multiply to $\rho v(\beta)\le\rho^2v(\beta)$.
Together with the respective depth-zero bounds these prove all three successor statements.
The second family of bounds for the earlier determinants is essential to control their derivatives.
Take $a=0,m=N$ and convert the recursive bounds to list bounds using w507898.
The equality $(\rho^2)^{|\ell|}=\rho^{2|\ell|}$ yields the two stated estimates.
See [reading iterated_deriv_bounds_of_subrings](../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L184-L218).

#### Constructing a finite family before choosing the valuation

For a set $T$, put $[T]=T\cup\{x+1:x\in T\}$.
The recursion w499190 in [P.M43443 215–255](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L215-L255) starts with $L_0=[T]$ and puts
$$
L_{a+1}=L_a\cup
\left[\left\{\frac{J_D(u')}{J_D(u)}:
u',u\in L_a^n\right\}\right].
$$
This is a sequence of sets of elements, not the sequence of subrings used in the preceding induction.
If $T$ is finite and contained in a subfield $E$ stable under all $D_i$, then every $L_a$ is finite and contained in $E$.
Adding one preserves finiteness and membership in a subfield.
There are only finitely many tuples in $L_a^n$, and the determinants lie in $E$ by the determinant expansion and stability under derivatives.
The ratios and their shifts by one therefore also lie in $E$.
The recursion contains $L_a$ at each successor, so it is monotone.

If $x\in T\cap O$, there exists $x'\in[T]$ of valuation one with $x'=x$ or $x'=x+1$.
When $v(x)=1$, keep $x$.
When $v(x)<1$, the strict ultrametric rule gives $v(1+x)=1$.
In both cases $D_i x'=D_i x$.
This is the unit-shift lemma w320796.
For dual coordinates $y$, the matrix of logarithmic derivatives is diagonal with entries $y_i^{-1}$, hence $J_D(y)\ne0$.
This also holds after replacing each coordinate by its chosen unit shift, because duality is unchanged.

The final theorem w490615 in [P.M43443 257–336](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43443.lean#L257-L336) assumes that $k$ has characteristic zero, that the subfield $E\subseteq\Omega$ is stable under each $D_i$, and that all dual coordinates $y_b$ lie in $E$.
Fix a finite subset $S_0\subseteq E$ and $N\in\mathbb N$.
Use the preceding recursion with $T=S_0\cup\operatorname{range}y$.
Before choosing a valuation, take the finite family
$$
\mathcal U=\{u\in L_N^n:J_D(u)\ne0\}.
$$
Every entry of every tuple in $\mathcal U$ is in $E$.
Fix a valuation ring $O$ containing every $y_b$. Independently choose $\beta\in S_0$ with $\beta\ne 0$.
At each level restrict the candidates to tuples with entries in
$$
T_a=\{x\in L_a:v(x)=1\text{ or }x=\beta\}.
$$
These sets contain the shifted dual coordinates $y'_b$ chosen in $L_0$.
Among the finitely many tuples with coordinates in $T_a$, select $u_a$ maximizing $v(J_D(u_a))$.
The existence of $y'$ with nonzero determinant ensures $J_D(u_a)\ne0$.
Thus $u_N\in\mathcal U$.
No compactness argument or maximum over an infinite set is used.

Define $B_a$ to be the subring generated by the elements of $L_a$ of valuation one.
It is monotone and lies in $O$.
If $[S']\subseteq L_a$, then $S'\cap O\subseteq B_a$: either a given element is itself a unit generator or it is its unit shift minus one.
This observation converts membership in the finite sets into membership in the subrings.
For $g\in T_a$, every coordinate replacement $u_a[i\leftarrow g]$ is still a candidate.
The maximizing property and w456248 imply $J_D(u_a[i\leftarrow g])/J_D(u_a)\in O$.
This ratio and its shift by one belong to $L_{a+1}$ by construction.
Hence the ratio belongs to $B_{a+1}$.
Apply the Cramer lemma with $B=B_{a+1}$ and the dual coordinates $y'$.
It gives
$$
J_D(u_a)^{-1}\in B_{a+1},\qquad
J_D(u_a)^{-1}D_i g/g\in B_{a+1}\quad(g\in T_a).
$$
For a generator $g$ of $B_a$ we have $v(g)=1$, so $g\ne0$.
Multiplying by $g\in B_{a+1}$ gives $J_D(u_a)^{-1}D_i g\in B_{a+1}$.
Subring induction extends this from generators to all of $B_a$.
The constant cases use $D_i0=D_i1=0$, the sum and negation cases use linearity, and the product case uses Leibniz and the inclusion $B_a\subseteq B_{a+1}$.
Since $\beta\in T_a$, the relative derivative condition also holds.
Put $\rho=v(J_D(u_N))$.
The membership of its inverse in $B_{N+1}\subseteq O$ gives $1\le\rho$.
Monotonicity of $T_a$ and maximality at $N$ give $v(J_D(u_a))\le\rho$ for $a<N$.
We can now apply w393119 with these data.
Every $g\in S_0\cap O$ lies in $B_0$ by the unit-shift observation.
The two conclusions are exactly
$$
v(D_\ell g)\le v(J_D(u_N))^{2|\ell|},
\qquad
v(D_\ell\beta)\le v(J_D(u_N))^{2|\ell|}v(\beta)
$$
for all $|\ell|\le N$.
The selected tuple has each coordinate of valuation one or equal to $\beta$, and $v(J_D(u_N))\ge1$.
The second option allows $\beta$ itself to be outside $O$.
The family $\mathcal U$ was fixed before either $O$ or $\beta$ was chosen.
See [reading the finite family construction](../Edition/P/AdditionalResults/F/FiniteLogJacobianDerivativeBounds.lean#L220-L341).

#### Cone coordinates, quotient derivatives and the Euler derivation

In [P.M55993 12–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L12-L22), the quotient rule is written
$$
D(x/y)=D(x)/y-(x/y)(D(y)/y)
$$
for $y\ne0$.
For an integer $m$ this implies
$$
\frac{Dg}{y^{m-1}}
=yD(g/y^m)+mD(y)(g/y^m).
$$
The proof uses the derivative of an integer power and nonvanishing of $y^m$.
It therefore includes negative exponents, not just natural homogeneous degrees.

For the chart results assume $k$ has characteristic zero. The structure Cone in [P.M55993 87–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L87-L97) contains $t+1$ elements $s_a$ of $\Omega$, dual derivations $D_a$ with $D_a s_b=\delta_{ab}$, and an intermediate field $E/k$.
All ratios $s_a/s_b$ belong to $E$, and each element of $E$ is algebraic over the field generated over $k$ by those ratios.
Each $s_a$ is nonzero by duality.
For a fixed index $a$ use the other indices, identified by the injection $\operatorname{succAbove}_a:\operatorname{Fin}(t)\to\operatorname{Fin}(t+1)$.
The chart derivations are
$$
\partial_{a,i}=s_aD_{\operatorname{succAbove}_a(i)}.
$$
The quotient rule gives $\partial_{a,i}(s_{\operatorname{succAbove}_a(j)}/s_a)=\delta_{ij}$.
This is w906997.
The Euler derivation $\mathcal E=\sum_b s_bD_b$ is constructed as a finite sum of scaled derivations.
It satisfies $\mathcal E(s_a)=s_a$ by duality.
For a ratio $s_i/s_j$, the quotient rule then gives $\mathcal E(s_i/s_j)=0$.
For each $a,b$, the derivative $s_aD_b(s_i/s_j)$ belongs to $E$, since its expression involves only ratios and values of the dual derivations on the coordinates, which are zero or one.
Apply w088531 with the generating set of ratios and the algebraicity hypothesis in Cone.
With $V=E\cdot1$ this proves $s_aD_b x\in E$ for all $x\in E$.
With $V=0$ and the Euler derivation it proves $\mathcal E(x)=0$ for all $x\in E$.
In particular each chart family preserves $E$, so the finite-family theorem can be applied there.
See [P.M55993 98–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L98-L140) and [reading chart derivations](../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L103-L145).

If $g/s_a^m$ belongs to $E$, then so does $g/s_b^m$, because multiplying by $(s_a/s_b)^m$ gives that expression.
This uses closure of the field under integer powers.
For a list $\ell$ of cone indices, apply the integer-power derivative formula to $D_\ell g$.
It gives
$$
\frac{D_{b::\ell}g}{s_a^{m-|\ell|-1}}
=s_aD_b\left(\frac{D_\ell g}{s_a^{m-|\ell|}}\right)
+(m-|\ell|)D_b(s_a)\frac{D_\ell g}{s_a^{m-|\ell|}}.
$$
Every term on the right belongs to $E$ when the preceding normalized derivative does.
The first belongs by the derivative-preservation property and the second by duality and closure under multiplication and integer scalars.
Starting with $g/s_0^m\in E$ and changing to chart $a$ gives the list induction w520808:
$$
D_\ell g/s_a^{m-|\ell|}\in E
$$
for every list and every chart.
The exponent drops by one per derivative even if $m-|\ell|$ becomes negative.
See [reading normalized derivatives](../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L119-L153).

#### Comparing the logarithmic Jacobians in different charts

For $u\in E^t$, w143093 in [P.M55993 149–174](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L149-L174) proves
$$
J_{\partial_a}(u)=(-1)^a J_{\partial_0}(u)
\left(\frac{s_a}{s_0}\right)^{t+1}.
$$
Construct a square $(t+1)$-by-$(t+1)$ matrix $A$ with first column $s_a e_0-s_0 e_a$.
Its other columns have entries $D_b u_i/u_i$.
The row vector $(s_b)_b$ annihilates its first column because $s_0s_a-s_as_0=0$.
It annihilates the other columns by the Euler identity on $E$.
The row vector is nonzero since $s_0\ne0$.
Hence $\det A=0$.
For any chart $b$, delete row $b$ and the first column.
Multiplying each of the remaining $t$ rows by $s_b$ gives the logarithmic derivative matrix for $\partial_b$.
Therefore $J_{\partial_b}(u)=s_b^t\det A_{b,0}$, with $A_{b,0}$ the minor matrix.
Expansion of $\det A=0$ along the first column gives
$$
s_a\det A_{0,0}=(-1)^a s_0\det A_{a,0}.
$$
Substitute the expressions for the two chart determinants and cancel the nonzero powers of $s_0$.
The resulting factor has exponent $t+1$, not $t$; the extra factor comes from the relation between the minors.
The sign has valuation one.
This calculation also covers $a=0$, with the identity sign and ratio one.
It uses no choice of a root of a determinant.
See [reading logJacobian_change_chart](../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L154-L179).

#### Integrality on a normalized chart

The monic-lifting lemma w912447 in [P.M55993 23–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L23-L40) identifies integrality of $z$ over $k[y]$ with existence of a monic polynomial $p(T)$ over $k[Y]$ such that evaluation of its coefficients at $y$ gives a relation at $z$.
Evaluation onto $k[y]$ is surjective because this subalgebra is its range.
A monic polynomial over $k[y]$ lifts along this surjection to a monic polynomial over $k[Y]$, by the monic polynomial lifting theorem.
Evaluation commutes with the coefficient map.
Conversely, mapping the coefficients of a monic relation preserves monicity and yields the required integral relation.
In w298752, [P.M55993 41–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L41-L55), if $O$ contains $k$ and each $y_i$, then it contains $k[y]$ by subalgebra induction.
An integral relation over $k[y]$ gives integrality over $O$ by the inclusion.
A valuation subring is integrally closed, hence $z\in O$.
This does not hold with mere algebraicity in place of integrality.

The same module also gives w351639: any element of the field generated by the ratios of a tuple $w$ has a representation as $P(w)/Q(w)$ where $P,Q$ are homogeneous of the same degree and $Q(w)\ne0$.
For a generating ratio use two variables of degree one, and for constants use degree zero.
For sums and products use common denominators and add the homogeneous degrees.
For inverses exchange numerator and denominator.
If the proposed denominator evaluates to zero, the source's field division gives zero; replace the expression by the degree-zero pair $(0,1)$.
This handles the zero cases of field generation without losing the nonvanishing denominator condition.
See [P.M55993 56–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L56-L83) and [reading homogeneous fractions](../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L61-L88).

Now suppose $g/s_0^m\in E$ and $g$ is integral over $k[s_b:b]$.
The normalized integrality assertion w566179 is in [P.M55993 176–208](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L176-L208).
For every $a$ it proves
$$
g/s_a^m\text{ is integral over }k[s_b/s_a:b].
$$
First $s_a$ is transcendental over $E$.
If it were algebraic over $E$, the Euler derivation, which is zero on $E$, would be zero on $s_a$ by w088531.
But it takes $s_a$ to $s_a\ne0$.
Next let $m_+=\max(m,0)$ as a natural number.
The element $(g/s_a^m)s_a^{m_+}$ equals $g s_a^{\max(-m,0)}$.
It is integral over $k[s_b]$ because both factors are integral there.
Lift its monic relation to a polynomial $p(T)$ over the polynomial ring in the $s_b$ by w912447.
Introduce an indeterminate $W$ over $E$.
Substitute $(s_b/s_a)W$ for each coefficient variable and $(g/s_a^m)W^{m_+}$ for the root variable.
This constructs a polynomial $q(W)\in E[W]$; every coefficient lies in $E$ by normalization and ratio membership.
At $W=s_a$, the substituted relation is exactly the original monic relation, so $q(s_a)=0$.
Transcendence forces $q=0$.
Evaluate at $W=1$.
The result is the same monic polynomial $p$, with coefficient variables evaluated at the ratios $s_b/s_a$, vanishing at $g/s_a^m$.
Apply the reverse direction of w912447 to obtain normalized integrality.
The proof uses a polynomial identity in a transcendental coordinate; it does not presume the original monic relation is homogeneous.
See [reading is_integral_div_coord_pow](../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L181-L213).

#### Transferring chart bounds back to cone derivatives

In w514945, [P.M55993 210–246](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L210-L246), fix a chart $a$ and a valuation subring $O$ containing all $s_b/s_a$.
Assume $g/s_0^m\in E$, $\rho\ge1$, and
$$
v(\partial_{a,\ell}(g/s_a^m))\le\rho^{|\ell|}\lambda
\quad (|\ell|\le N).
$$
The conclusion is the same bound for the normalized cone derivative $D_\ell g/s_a^{m-|\ell|}$, for cone-index lists of length at most $N$.
The induction proves the stronger recursive-control statement: when $|\ell|+n\le N$, the normalized derivative has depth-$n$ control for the chart derivations at bound $\rho^{|\ell|}\lambda$.
The empty-list case is w507898 applied to the given chart bounds.
For the successor, use depth $n+1$ control for the preceding normalized derivative $z\in E$.
If the next index $b$ is not $a$, then $s_aD_bz$ is one of the chart derivatives and the required control follows immediately.
If $b=a$, use the Euler identity on $z$ to write
$$
s_aD_a z=-\sum_{i<t}
(s_{\operatorname{succAbove}_a(i)}/s_a)\partial_{a,i}z.
$$
Each ratio is in $O$ and has chart derivatives equal to zero or one.
The coordinate-control lemma supplies bound one at every required depth.
The product, finite-sum and negation lemmas therefore control this expression at the same bound as the other chart derivatives.
In the recurrence for the normalized cone derivative the other summand is $(m-|\ell|)D_b(s_a)z$.
Its scalar multiplier is an integer or zero by duality; it belongs to $O$ and all its chart derivatives vanish.
Thus that summand has the preceding bound, which can be increased by a factor $\rho$ because $\rho\ge1$.
The sum has the desired successor bound.
Take $n=0$ to obtain the assertion for the normalized cone derivative itself.
See [reading valuation_bound_of_chart_derivatives](../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L215-L251).

Finally define the chart factor
$$
B(u,a)=J_{\partial_0}(u)(s_a/s_0)^{t+1}.
$$
The final result w570589 in [P.M55993 248–284](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55993.lean#L248-L284) fixes a finite family $g_i$, integer exponents $m_i$ with $g_i/s_0^{m_i}\in E$, and a derivative cutoff $N$.
For each chart $a$, use w490615 with the dual chart coordinates and the finite set containing one and all $g_i/s_a^{m_i}$.
The chart derivations preserve $E$, and all these elements belong to $E$.
The union of the finite families over the $t+1$ charts is a finite family $\mathcal U$ independent of the valuation.
Every member has entries in $E$ and nonzero $J_{\partial_0}$, by the chart determinant identity.
For a member of the chart-$a$ family, $v(B(u,a))=v(J_{\partial_a}(u))$ since the two determinants differ by a sign.

Fix $O$ containing $k$ and all the ratios with denominator $s_a$.
Apply w490615 first to the distinguished element $\beta=1$.
The selected $u$ has all entries of valuation one, including those equal to $\beta$, and $v(B(u,a))\ge1$.
If $g_i$ is integral over the cone coordinate algebra, the normalized integrality theorem and integral closedness imply $g_i/s_a^{m_i}\in O$.
The absolute branch of w490615 therefore controls every chart derivative of this normalized element at
$v(J_{\partial_a}(u))^{2|\ell|}$.
Apply w514945 with $\rho=v(J_{\partial_a}(u))^2$ and $\lambda=1$.
Using the determinant comparison and multiplicativity yields, simultaneously for all such integral $g_i$ and $|\ell|\le N$,
$$
v(D_\ell g_i/s_a^{m_i-|\ell|})\le v(B(u,a)^{2|\ell|}).
$$
For the separate relative branch, fix $i$ with $g_i\ne0$.
Then $\beta=g_i/s_a^{m_i}$ is nonzero, so w490615 gives a possibly different $u$ in the same finite family.
Use its relative chart bound and w514945 with $\lambda=v(\beta)$.
This gives
$$
v(D_\ell g_i/s_a^{m_i-|\ell|})
\le v(B(u,a)^{2|\ell|}g_i/s_a^{m_i}).
$$
No integrality hypothesis on $g_i$ is needed for this second branch.
The source keeps the two choices of $u$ separate.
It does not assert valuation one for all coordinates of the relative-branch tuple.
These are the simultaneous absolute and individual relative estimates of the reading theorem
[radius2](../Edition/P/AdditionalResults/C/ConeDerivationsAndValuationBounds.lean#L254-L289).

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $g$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

### Polynomial Taylor estimates and finite Jacobian covers

The geometric part of the height argument uses the polynomial lemmas in P.M73753.
These supply both a local estimate at a displaced root and a finite family of polynomial Jacobians detecting two vanishing coordinates.
The latter is a Noetherian finiteness statement, not a numerical bound on the cardinality of that family.
Throughout the module $k$ is a field, $\Omega$ is an extension field, and characteristic zero is assumed in the lemmas that use it.
Use $\partial_i$ for the partial derivation of a multivariate polynomial ring.

#### A one-variable displacement of a multivariate polynomial

For a family of univariate polynomials $g_j(T)$ over $\Omega$, evaluating a multivariate polynomial $P$ at the family gives a univariate polynomial.
The identity w457270 in [P.M73753 13–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L13-L18) is
$$
(P(g_j(T)))|_{T=x}=P(g_j(x)).
$$
It is proved by multivariate polynomial induction: constants, sums and multiplication by a variable.
The variable type is arbitrary, and either field can have positive characteristic.

Fix a point $s=(s_j)$ and a distinguished index $i$.
Set $g_j(T)=s_j$ for $j\ne i$ and $g_i(T)=T+s_i$.
Write $q(T)=P(g(T))$.
In w065055, [P.M73753 21–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L21-L37), the formal univariate derivative satisfies
$$
q'(T)=(\partial_i P)(g(T)).
$$
The constant and sum cases follow from the corresponding derivative rules.
For multiplication by $X_j$, split into $j=i$ and $j\ne i$.
In the first case the derivative of $T+s_i$ is one and the partial derivative of $X_i$ is one.
In the second both corresponding derivatives vanish.
The induction hypothesis and Leibniz in the two polynomial rings identify the remaining terms.
Iteration gives
$$
q^{(m)}(T)=((\partial_i)^mP)(g(T))
$$
by w328333, using one application of the derivative identity at each successor step.
No commutation between different partial derivatives is required here.
By w351057, evaluating $q$ at $T=x$ gives $P(s[i\leftarrow s_i+x])$.
The coefficient identity w677034 follows from the coefficient-zero formula for the $m$th univariate derivative:
$$
m!\,[T^m]q=((\partial_i)^mP)(s).
$$
The proof evaluates the iterated derivative at zero, where the updated tuple is again $s$.
The factorial appears as a multiplier; this identity itself does not divide by it and remains valid in arbitrary characteristic.

The degree estimate w007826 in [P.M73753 77–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L77-L85) applies more generally to any family $g_j$ of univariate polynomials of degree at most one.
Expand $P$ over its monomial support.
The natural degree of the summand with exponent vector $\alpha$ is at most $\sum_j\alpha_j\operatorname{natDegree}(g_j)\le\sum_j\alpha_j$.
Multiplication by the constant coefficient cannot increase this bound.
The sum of the exponent entries is at most the total degree of $P$.
The univariate degree bound on a finite sum now gives $\deg q\le\deg P$.
This includes zero coefficients and constant substitutions.

#### The valuation inequality at a displaced root

The theorem w116425 in [P.M73753 87–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L87-L130) assumes characteristic zero and a valuation subring $O$ containing the image of $k$.
Write $v$ for its multiplicative valuation.
For a multivariate polynomial $\beta$ and a tuple $s$, assume
$$
\beta(s[i\leftarrow s_i-\delta])=0,\qquad \beta(s)\ne0.
$$
The conclusion is that for some integer $a$ with $1\le a\le\deg\beta$,
$$
v(\beta(s))\le v(\delta)^a\,v(((\partial_i)^a\beta)(s)).
$$
To see the exact role of the hypotheses, form $q$ as above for $\beta$.
Its degree is at most $d=\deg\beta$, and $q(-\delta)=0$ by the evaluation identity.
Expand this equation as a finite sum over $0,\ldots,d$:
$$
0=\sum_{m=0}^d q_m(-\delta)^m.
$$
Characteristic zero gives $m!\ne0$ in $k$, hence in $\Omega$.
The coefficient identity now yields $q_m=(m!)^{-1}((\partial_i)^m\beta)(s)$.
The inverse factorial is the image of a scalar of $k$ and therefore lies in $O$.
In particular its valuation is at most one; no growth bound on real factorials is used.
The constant term is $q_0=\beta(s)$.

Suppose the desired inequality fails for every $1\le m\le d$.
Then
$$
v(q_m(-\delta)^m)
\le v(\delta)^m v(((\partial_i)^m\beta)(s))
<v(\beta(s)).
$$
The valuation of $\beta(s)$ is nonzero by hypothesis.
The strict finite-sum valuation inequality makes the sum of the positive-degree terms have strictly smaller valuation than $\beta(s)$.
But the root equation says that this sum equals $-\beta(s)$.
Negation preserves valuation, a contradiction.
Thus there must be a positive index as claimed.
If the degree is zero, the same contradiction excludes the hypothesized displaced root.
The estimate concerns one nonvanishing iterated partial derivative, not a bound on the entire Taylor expansion.
See [reading evaluation and Taylor estimates](../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L19-L136).

#### Passing from homogeneous to affine chart equations

For a tuple $s$ of length $t+1$ and an index $j$ with $s_j\ne0$, put $z_i=s_{\operatorname{succAbove}_j(i)}/s_j$.
In [P.M73753 132–150](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L132-L150), w378002 identifies the field generated by all ratios of coordinates of $s$ with $k(z_i:i<t)$.
Every $s_a/s_j$ is either one or one of the selected chart coordinates.
If $s_b\ne0$, express $s_a/s_b=(s_a/s_j)/(s_b/s_j)$.
The right side belongs to the chart field.
If $s_b=0$, the source's field division gives zero, also in that field.
The converse inclusion holds because each chart coordinate is one of the generating ratios.
This identifies actual intermediate fields inside $\Omega$, without any assertion that every original coordinate is nonzero.

In w886272, [P.M73753 152–167](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L152-L167), suppose $t$ elements generate an intermediate field $L$ of transcendence degree $t$.
Lift the tuple into $L$.
The lifted tuple generates the top intermediate field over $k$, since mapping back into $\Omega$ gives the defining generated field.
Thus $L$ is algebraic over the field generated by the lifted tuple.
The finite-family transcendence-basis theorem, using the equality of the tuple cardinality and transcendence degree, makes that tuple a transcendence basis.
Mapping by the inclusion into $\Omega$ gives algebraic independence of the original tuple.
The conclusion uses the exact length $t$, rather than asserting that any finite generating tuple is independent.

For a homogeneous polynomial $G$ of degree $e$ in finitely many variables, w757346 establishes
$$
G(c\,y)=c^eG(y)
$$
over a commutative $k$-algebra, by expanding the monomial support.
For each exponent in that support, the sum of its entries equals $e$, so the product of the factors of $c$ is $c^e$.
In w731145, [P.M73753 182–195](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L182-L195), take $c=s_j$ in a field and normalize the tuple by this coordinate.
The chart polynomial $G_j$ is obtained by setting variable $j$ to one and identifying the remaining variables with the $t$ affine variables.
The composition law for evaluation gives
$$
G(s)=s_j^e G_j(z).
$$
The proof uses the finite index decomposition into $j$ itself and the image of $\operatorname{succAbove}_j$.

Suppose now the field generated by all coordinate ratios has transcendence degree $t$, the tuple $s$ is not identically zero, and $G$ is homogeneous and nonzero.
Theorem w906055 in [P.M73753 197–224](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L197-L224) asserts $G(s)\ne0$.
Choose a nonzero coordinate $s_j$.
By the two field lemmas the associated chart coordinates $z$ are algebraically independent.
It remains to prove $G_j\ne0$.
For this, apply the same homogeneous evaluation identity to the generic tuple of all $t+1$ polynomial variables in the fraction field of the polynomial ring.
Each generic coordinate is nonzero by injectivity of localization.
If $G_j=0$, this identity would say that the image of $G$ in the fraction field is zero.
Injectivity would give $G=0$, contradicting the hypothesis.
So $G_j$ is a nonzero polynomial.
Independence of $z$ gives $G_j(z)\ne0$, and multiplication by $s_j^e\ne0$ proves the theorem.
This is a homogeneous nonvanishing test; the original tuple of length $t+1$ need not be algebraically independent.
See [reading homogeneous chart lemmas](../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L138-L230).

#### Partial derivations and the evaluation chain rule

In [P.M73753 226–234](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L226-L234), w136888 constructs derivations of the fraction field of $k[X]$ whose restrictions to polynomials are the partial derivatives.
The localization is formally étale over the polynomial ring.
Compose each polynomial partial derivation with inclusion into the fraction field.
Use the universal Kähler differential to turn it into a linear map on the module of differentials.
Extend that linear map by base change to the fraction field and use the inverse of the formally étale comparison of differentials.
Composing with the universal derivation of the fraction field gives the required derivation.
The comparison sends the differential of each polynomial to the base-changed differential of that polynomial.
This proves the restriction identity, rather than requiring an independent choice of transcendence coordinates in the fraction field.

For an arbitrary $k$-derivation $D$ of $\Omega$, the chain rule w544988 in [P.M73753 236–255](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L236-L255) is
$$
D(P(y))=\sum_i(\partial_i P)(y)D(y_i).
$$
Here the index type is finite.
Polynomial induction proves it for constants and sums using $D(k)=0$ and additivity.
For multiplication by $X_j$, the polynomial partial Leibniz rule makes the $i$th summand equal to
$$
y_j(\partial_i P)(y)D(y_i)+
\begin{cases}P(y)D(y_j)&i=j,\\0&i\ne j.\end{cases}
$$
Summing uses the induction hypothesis for the first terms and the single surviving term for the second.
The ordinary Leibniz rule gives precisely $D(P(y)y_j)$.
This establishes the chain rule on arbitrary evaluated polynomials.
See [reading partial derivations and chain rule](../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L232-L261).

#### Extracting a finite family of open witnesses on prime ideals

The general Noetherian lemma w472221 in [P.M73753 257–285](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L257-L285) starts with an ideal $I$ of a commutative Noetherian ring $R$ and a predicate $\Phi(x,p)$ on witness objects and ideals.
Assume that for every prime $p\supseteq I$ one can choose $x$ and $j\notin p$ such that
$$
p'\text{ prime},\quad p\subseteq p',\quad j\notin p'
\quad\Longrightarrow\quad\Phi(x,p').
$$
The conclusion is a finite set of witness objects such that for every prime containing $I$, at least one member of that finite set satisfies $\Phi$.
The proof uses Noetherian induction on ideals $J\supseteq I$.
At each $J$, first consider an individual minimal prime $p$ over $J$.
Choose the witness $x$ and element $j$ from the hypothesis.
The ideal $p+(j)$ strictly contains $J$.
Indeed $J\subseteq p$ and $j\in p+(j)$, whereas $j\notin p$.
Apply the induction hypothesis to $p+(j)$ to get a finite family $T_p$.
For a prime $q\supseteq p$, there are two cases.
If $j\in q$, then $q\supseteq p+(j)$ and is covered by $T_p$.
If $j\notin q$, the original witness $x$ covers it.
Thus $T_p\cup\{x\}$ covers all primes containing $p$.
There are finitely many minimal primes over $J$ because the ring is Noetherian.
Take the union of those finite families.
Every prime containing $J$ contains some minimal prime over $J$, so the union covers every such prime.
Taking $J=I$ proves the lemma.
The argument makes no assumption that $\Phi$ is itself monotone in the prime ideal; it uses the explicit persistence condition away from $j$.
It supplies finiteness, not an explicit degree or cardinality bound.

#### Elimination in one selected variable

The denominator-clearing lemma w919953 in [P.M73753 287–293](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L287-L293) works over a domain $R$ with fraction field $K$.
For any $p\in K[T]$, integer normalization for the localization produces $d\in R\setminus\{0\}$ and $P\in R[T]$ with
$$
P_K=d\,p.
$$
This is a single scalar denominator for the whole polynomial, not a choice of a different denominator at each subsequent equation.

For w113353, take a prime polynomial $F\in R[T]$ of nonzero degree.
To prove primitivity, suppose a constant polynomial $C(r)$ divides $F$.
Write $F=C(r)q$.
Since $F\ne0$, the scalar $r$ is nonzero.
Primality gives either $F\mid C(r)$ or $F\mid q$.
The former would imply $\deg F\le0$, impossible.
In the latter case write $q=Fs$ and cancel the nonzero factor $F$ in $F=F C(r)s$.
Thus $C(r)s=1$ and $r$ is a unit of $R$.
Every constant divisor has unit coefficient, which is the primitive condition used in the fraction-field argument.

In w985771, [P.M73753 312–332](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L312-L332), further assume $R$ is a GCD domain, $F$ is prime and $F\nmid G$.
The conclusion is
$$
AF+BG=C(d),\qquad d\in R\setminus\{0\}
$$
for some $A,B\in R[T]$.
If $\deg F=0$, take $A=1$, $B=0$, and $d=F_0\ne0$.
For positive degree, primitivity and Gauss's lemma give irreducibility of the image of $F$ over $K$.
Primitivity also shows that divisibility after passing to $K$ would imply $F\mid G$ over $R$, so this divisibility is excluded.
Consequently the two polynomials over $K$ are coprime.
Choose Bézout coefficients $u,v$ with $uF_K+vG_K=1$.
Clear denominators separately as $U_K=d_1u$ and $V_K=d_2v$, with $d_1,d_2\ne0$.
Then $A=C(d_2)U$, $B=C(d_1)V$ and $d=d_1d_2$ satisfy the stated equality after mapping to $K[T]$.
Injectivity of that map gives it over $R[T]$.
This is not a Bézout identity with right side one over $R[T]$; the nonzero constant in the selected variable is sufficient.

For polynomials $f,g$ in finitely many variables over $k$ with $f$ prime and $f\nmid g$, fix an index $i$.
In [P.M73753 334–368](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L334-L368), split the variable set into $i$ and the subtype of indices unequal to $i$.
Renaming and the option-variable algebra equivalence identify the polynomial ring with $R[T]$ for $R=k[X_j:j\ne i]$.
This coefficient ring is a GCD domain.
Apply w985771 to the images of $f,g$.
Transporting its identity back gives
$$
af+bg=\operatorname{rename}(d)
$$
with $d\ne0$ a polynomial in the other variables only.
The renamed polynomial remains nonzero because the variable inclusion is injective.
Its partial derivative in variable $i$ is zero, since that variable is absent from its variable support.
Thus w730578 supplies a nonzero combination of $f$ and $g$ killed by $\partial_i$.
The coefficients $a,b$ are not required homogeneous.
The subsequent argument must therefore take a homogeneous component before using a minimal homogeneous degree.

#### Minimal homogeneous relations with nonvanishing partials

In [P.M73753 370–396](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L370-L396), commutativity of the partial derivations is proved by checking that their commutator is zero on each polynomial variable.
Derivation extensionality then gives zero on the whole ring.
Also, if $\partial_iQ=0$, the same holds for every homogeneous component of $Q$.
The coefficient formula for a partial derivative uses the coefficient at the exponent with one added in coordinate $i$.
Restricting the support to a homogeneous degree either retains that coefficient or makes it zero.
It follows directly that each component's derivative vanishes.
No cancellation between derivatives of different homogeneous degrees is needed.

Theorem w421243 in [P.M73753 398–434](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L398-L434) fixes a prime ideal $p\subset k[X_0,\ldots,X_t]$ with $X_0\notin p$.
Let $S$ be a predicate on polynomials closed under every partial derivative.
Assume $p$ contains some nonzero homogeneous polynomial satisfying $S$.
Choose such a polynomial $f$ with least homogeneous degree $d$.
Its degree is positive: a nonzero degree-zero polynomial over a field is a unit, impossible in a proper prime ideal.
The lemma proves that some chart partial $\partial_{i+1}f$ is not in $p$.
Otherwise all the chart partials belong to $p$.
Euler's homogeneous identity is
$$
d f=X_0\partial_0 f+\sum_{i<t}X_{i+1}\partial_{i+1}f.
$$
As $f\in p$, subtraction gives $X_0\partial_0 f\in p$.
Primality and $X_0\notin p$ imply $\partial_0 f\in p$.
Thus every partial belongs to $p$.
If any such derivative were nonzero, it would satisfy $S$ and be homogeneous of degree $d-1$, contradicting minimality of $d$.
All the derivatives must therefore be zero.
The Euler identity yields $df=0$, impossible because $d>0$, characteristic zero and $f\ne0$.
The argument specifically ensures a partial in the chart variables, not just one involving $X_0$.

With the unrestricted predicate, the selected polynomial of least degree is itself prime.
This is w364171 in [P.M73753 436–450](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L436-L450).
A nonzero homogeneous polynomial's factors are homogeneous, using the earlier homogeneous-factor theorem.
For a factorization $f=ab$, degrees add, so $d=\deg a+\deg b$.
Since $p$ is prime, either $a$ or $b$ belongs to $p$.
That factor is nonzero and homogeneous and hence has degree at least $d$ by minimality.
The other factor has degree zero and is a unit.
Also $f$ is not a unit because it belongs to $p$.
Thus $f$ is irreducible and, in the polynomial UFD over a field, prime.
No irreducibility of every homogeneous relation in $p$ is assumed.

#### Two partial derivatives in triangular position

The hypothesis of w996433 in [P.M73753 452–487](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L452-L487) is a set $A$ of homogeneous polynomials with no common prime divisor, in the explicit sense that for every prime polynomial $\beta$ there exists $P\in A$ with $\beta\nmid P$.
Suppose $A\subseteq p$, $p$ is prime and $X_0\notin p$.
Use the condition for $X_0$ to obtain a nonzero element of $A$.
The minimal-degree lemma with $S$ unrestricted produces a nonzero homogeneous $f\in p$ and a chart index $i$ with $\partial_{i+1}f\notin p$.
The prime-polynomial lemma shows $f$ is prime.
The hypothesis on $A$ now gives a homogeneous $P'\in A$ with $f\nmid P'$.
Eliminate variable $i+1$ using w730578.
There are polynomials $a,b$ such that $Q=af+bP'\ne0$ and $\partial_{i+1}Q=0$.
Both $f,P'$ belong to $p$, so $Q\in p$.
Choose a nonzero homogeneous component $Q_n$ of $Q$.
Such a component exists because the sum of the homogeneous components equals $Q$.
One must prove $Q_n\in p$; it does not follow just from $Q\in p$, as $p$ need not be homogeneous.
Instead use homogeneity of $f$ and $P'$ separately.
The earlier homogeneous-factor/component lemma implies that every homogeneous component of $af$ is a multiple of $f$, and every component of $bP'$ is a multiple of $P'$.
Thus $Q_n\in p$ by additivity of the component map.
Also $\partial_{i+1}Q_n=0$ by the partial derivative component lemma.

Apply w421243 a second time, now with the predicate $S(h)$ meaning $\partial_{i+1}h=0$.
It is closed under all partial derivatives by commutativity.
The nonzero homogeneous $Q_n\in p$ witnesses its nonemptiness.
Obtain $h\in p$ satisfying $S$ and a chart index $j$ such that $\partial_{j+1}h\notin p$.
Necessarily $j\ne i$, since $\partial_{i+1}h=0\in p$.
The result is the pair
$$
f,h\in p,\qquad
\partial_{i+1}f\notin p,\quad
\partial_{j+1}h\notin p,\quad
\partial_{i+1}h=0,\quad i\ne j.
$$
The vanishing of the last partial is an equality of polynomials, stronger than vanishing modulo $p$.
See [reading elimination and minimal-degree lemmas](../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L293-L493).

#### From the triangular pair to a finite Jacobian cover

For a $t$-tuple of polynomials $F$, w911394 in [P.M73753 489–490](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L489-L490) defines the chart Jacobian
$$
J(F)=\det(\partial_{a+1}F_i)_{a,i<t}.
$$
Rows index differentiation variables and columns index the tuple entries.
For the coordinate tuple $F_i=X_{i+1}$, this matrix is the identity.
Changing the tuple entry at $i$ to $f$ changes exactly column $i$ to the corresponding partial derivative vector.
The determinant of the identity with its $i$th column changed to $v$ is $v_i$ by the column-sum determinant formula.
If the $i$th and $j$th columns are changed to $v,w$, with $i\ne j$ and $w_i=0$, the resulting matrix equals the product of the two separately changed identity matrices.
To check this product, every column other than $j$ already equals the corresponding column of the first matrix.
At $j$ the product is the first matrix applied to $w$.
Since $w_i=0$, the changed $i$th column contributes zero, leaving $w$ itself.
Multiplicativity of determinant now gives $v_iw_j$.
These are w007377 and w782648.
For the corresponding tuple modifications, w649463, w335759 and w999078 identify the matrix columns and yield
$$
J((X_{a+1})[i\leftarrow f][j\leftarrow h])
=\partial_{i+1}f\,\partial_{j+1}h
$$
when $i\ne j$ and $\partial_{i+1}h=0$.
This uses precisely the triangular pair previously constructed.
See [reading chart Jacobian identities](../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L495-L552).

The final theorem w382461 in [P.M73753 548–580](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L548-L580) retains the homogeneous-set and no-common-prime-divisor assumptions on $A$.
It seeks a finite set of polynomial tuples $\mathcal F$ such that for every prime $p$ containing $A$ and $X_0-1$ there exists $F\in\mathcal F$ with
$$
J(F)\notin p,\qquad
F_i,F_j\in p\ \text{for some distinct }i,j.
$$
Apply the Noetherian finite-cover lemma to the ideal generated by $A\cup\{X_0-1\}$.
For any prime containing this ideal, $X_0\notin p$: otherwise subtracting $X_0-1$ would put one in $p$.
The triangular-pair theorem now gives $f,h,i,j$ with the preceding properties.
Replace the $i$th and $j$th coordinates of the standard variable tuple by $f$ and $h$ to obtain $F$.
Its entries $F_i=f,F_j=h$ belong to $p$.
The chart determinant equals the product of the two partial derivatives and therefore does not belong to $p$, by primality.
Take the persistence element in the Noetherian lemma to be $J(F)$ itself.
For every prime $p'\supseteq p$ avoiding $J(F)$, the two entries remain in $p'$ by inclusion, and the determinant remains outside by the avoidance condition.
This verifies the exact persistence hypothesis of w472221.
The resulting finite family works for every prime in the specified chart.
In particular, the Jacobian witnesses are fixed before choosing the prime.
The conclusion does not require that every entry of a witness tuple is homogeneous, nor that every point has the same vanishing pair of entries.
The cover is the algebraic input for the later estimates at places where polynomial values vanish while a chart Jacobian is a unit.
See [reading exists_finite_jacobian_cover](../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L554-L586).

### Attaining a zero-weight local bound and lifting a basis from the residue field

The lower-dimensional scaled-basis statement v003300, [P.M61470 100–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L100-L101), is the input used in the second case of the relative fibre theorem w811979.
The proof v017346 in [P.M29583 13–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29583.lean#L13-L153) starts from an induction bound in dimension $d$ and works in dimension $d+1$.
Its given data are a nonzero scale $\Theta$, a positive degree $w$, and a tuple $b$ indexed by $\operatorname{Option}(\sigma)$.
The ratios $b_{\rm some(j)}/b_{\rm none}$ form a transcendence basis over the original base field $k$.
Each $b_o\Theta^w$ satisfies uniform level control at degree $w$.
The base is finitely generated over the algebraic-number field and the frame is the original frame $D$ on $K/k$.
The desired result is a basis $f$ with a degree $N$ such that
$$
0<N\le(d+4)B
$$
and w391041 for $D,k,\Theta,b,N,f$.
There are two local clauses of this condition, both at valuations at which an output coordinate has value at least one.
The first allows the uniformizer power for weight zero.
The second has no uniformizer twist when all the input coordinates $b_o$ are integral.
The proof first constructs an attaining section at a place of weight zero, then uses induction in its residue field.
The construction is not a choice of an arbitrary place with nonintegral input.

#### Powers of a uniformizer and separation of finitely many places

The local argument in [P.M80183 12–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L12-L29) uses a relative discrete valuation ring $O$ and a uniformizer $\pi$.
For every nonzero $a\in O$, the value of $a$ is $v_O(\pi)^c$ for some natural number $c$.
Choose an irreducible element $\varpi$ of the DVR.
Every nonzero integral element is a unit times a nonnegative power of $\varpi$, so its value is a power of $v_O(\varpi)$.
In particular the uniformizer $\pi$ has such a power representation.
The exponent cannot be zero, since $v_O(\pi)<1$.
Consequently $v_O(\pi)\le v_O(\varpi)$.
The maximality clause of the uniformizer condition also gives $v_O(\varpi)\le v_O(\pi)$.
Their values agree, proving w857491 with the given $\pi$, not only with a separately chosen irreducible element.

It follows that whenever $v_O(h)<1$, the element $h^r\psi$ belongs to $O$ for all sufficiently large natural numbers $r$, for any fixed $\psi\in K$.
If $\psi$ is already integral, all nonnegative powers work.
Otherwise $\psi$ is nonzero and its inverse belongs to $O$.
Write $v_O(\psi^{-1})=v_O(\pi)^c$ as above.
Since $v_O(h)\le v_O(\pi)$, for $r\ge c$ one has $v_O(h)^r\le v_O(\psi^{-1})$.
Multiplication by $v_O(\psi)$ gives the membership criterion.
This is v447657.
It is an eventual statement for one fixed element; finite conjunctions will later provide a single exponent for finitely many constraints.

The inverse-value lemma v651521 in lines 30–32 says that $a\notin O$ implies $v_O(a^{-1})<1$.
This follows from $v_O(a)>1$ and the inverse-value identity.
Use it to show that two relative DVRs with uniformizers cannot be properly nested.
Indeed, suppose $O\subseteq O'$ and choose $a\in O'\setminus O$.
Then $v_O(a^{-1})<1$.
The preceding eventual-integrality result gives some $r$ for which $a^{-r}(\pi')^{-1}\in O$, with $\pi'$ a uniformizer of $O'$.
This element belongs to $O'$ by inclusion.
Multiplication by $a^r\in O'$ gives $(\pi')^{-1}\in O'$, contrary to the strict value of $\pi'$.
Thus the rings coincide.
This is the lemma top in lines 33–37.

The finite-place separation result v987712 in [P.M80183 39–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L39-L57) assumes an injectively indexed finite family $(P_s)$ of relative DVRs, with a uniformizer in each.
For a prescribed index $s$ and a finite set $\Psi\subset K$, it produces $\rho$ satisfying
$$
v_{P_s}(\rho)=1,\qquad
\rho\psi\in P_r\quad(r\ne s,\ \psi\in\Psi).
$$
For each other index $r$, non-inclusion of the two distinct rings gives $x\in P_s\setminus P_r$.
One needs an element that is integral at all the places and strictly small at $P_r$, while keeping value one at $P_s$.
For each index $j$, at most one scalar $c\in k$ satisfies $v_{P_j}(x-c)<1$.
If two distinct scalars did, their difference would have value strictly below one by subtraction.
But a nonzero scalar of $k$ and its inverse belong to every $P_j$, so its value is one.
The finite union of these exceptional scalar sets is finite.
Since the base field has characteristic zero and is infinite, choose $c$ outside their union.
Then $v_{P_j}(x-c)\ge1$ at every index.
At $P_s$ it is also at most one, since $x,c\in P_s$.
At $P_r$ it is strictly above one: otherwise adding $c$ to the integral element $x-c$ would make $x$ integral.
Thus $h_r=(x-c)^{-1}$ has the required values.
For $r=s$ take $h_s=1$.
The product $h=\prod_r h_r$ has value one at $P_s$ and strictly below one at every other place, since all its factors there have value at most one.
For each of the finitely many other places and each $\psi\in\Psi$, eventual integrality applies to $h^n\psi$.
Intersect the finitely many eventual conditions and choose a common exponent.
Then $\rho=h^n$ satisfies both requirements.
The argument does not prescribe the residue of $\rho$ at $P_s$, only that it is a unit there.

#### Local sections and common control of finitely many multipliers

The predicate w964983, [P.M80183 60–75](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L60-L75), abbreviates the local degree-$m$ determinant condition for $g\pi^\nu$ with factor $\gamma$, for every uniformizer $\pi$ of $O$.
If $g'=hg$ and $v_O(h)\gamma\le\gamma'$, the scalar multiplication rule transfers the condition for $g$ to that for $g'$ with the new factor.
In particular multiplication by an integral $h$ preserves the original factor.
At an adapted basis $u$ for $O$ with distinguished uniformizer $u_i$ and weight $\mu(O)=0$, the predicate with exponent $m-\lceil m/\mu(O)\rceil=m$ and factor one has the equivalent form
$$
v_O(gu_i^m)\le v_O(\Delta_D(u))^m.
$$
One direction tests the uniformizer $u_i$ and uses the adapted-basis Jacobian criterion.
In the reverse direction every uniformizer $\pi$ has value at most $v_O(u_i)$.
Hence the bound for $gu_i^m$ gives the bound for $g\pi^m$, to which the other direction of the Jacobian criterion applies.
This equivalence w846900 includes degree zero.
The source uses the natural-number ceiling division convention at zero.

A separate preliminary result w641148, [P.M80183 76–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L76-L88), begins with a positive-degree witness $(l,y,g)$ for the weighted sections.
For any finite set $\Phi$ of multipliers it constructs a positive degree $m$ and a nonzero $t$ such that every $\phi t$, for $\phi\in\Phi$, has adapted control with factor one at degree $m$.
No positivity of all the weights is needed for this lemma.
The algebraic-tuple estimate applies to $\Phi$ because $K$ is algebraic over $k(y)$.
It returns $d_0\ne0$ and $L$ such that
$$
v_O(d_0)H_\Phi(O)\le H_y(O)^L
$$
at each relevant valuation.
Set $m=l(L+1)$ and $t=d_0g^{L+1}$.
At a particular valuation choose a nonzero $a$ from $\{1\}\cup\operatorname{range}(y)$ attaining $H_y(O)$.
The witness condition gives adapted control for $g$ and $ga$ at degree $l$.
Induction with the product rule gives control for $(ga)^r g$ at degree $l(r+1)$ with factor one.
At $r=L$, multiply by $d_0\phi/a^L$.
Its value is at most one by the algebraic-tuple estimate and $v_O(a)=H_y(O)$.
The resulting product is $\phi t$.
This proves the desired adapted control at every valuation, although the maximizing $a$ was chosen separately at each one.
The exponent and common multiplier themselves do not depend on the valuation.

#### Choosing adapted charts for the zero-weight places

The setup of w996675 in [P.M80183 89–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L89-L102) fixes an adapted basis at a relative valuation ring and a finite set $T$ already integral there.
Let $T_0$ witness the generic-multiplicity-one condition for $\mu$.
The distinguished coordinate of the basis can be replaced by a uniformizer, retaining the adapted-basis property.
For an arbitrary element $b$ and all elements $\tau\in T_0$, choose a single natural exponent $C$ such that
$$
u_i^C b\in O,\qquad u_i^C\tau\in O.
$$
The eventual-integrality result and the finite conjunction justify this choice.
Apply the supplied finite-chart enlargement condition to the finite set
$T\cup\{u_i^C\tau:\tau\in T_0\}$.
It yields $A$ containing that set, all of whose elements are integral in $O$, with the required chart property.
If another relative DVR $U$ contains $A$ and $v_U(u_i)=1$, the integrality of every $u_i^C\tau$ implies the integrality of $\tau$.
Hence $\mu(U)=1$ by the defining property of $T_0$.
This additional conclusion is the reason to include the scaled exceptional set in $A$.
In particular it does not assert that all valuations containing $A$ have weight one.

Now consider the hypotheses of v537254 in [P.M80183 103–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L103-L120).
There is a transcendental $b\in K$ which belongs to every relative valuation ring with nonzero weight.
There is a family $\mathcal G$ of test rings with adapted bases.
Its subset $\mathcal G_0=\{O\in\mathcal G:\mu(O)=0\}$ is finite.
For each degree $m$, a finitely generated submodule $R_m$ consists of adapted-controlled elements with factor one.
Conversely the local bounds at all rings of $\mathcal G$ suffice for membership of $R_m$.
The proof also has the preceding common-multiplier conclusion for every finite set of multipliers.
For each $O\in\mathcal G_0$, use w996675 to choose an adapted basis $u(O)$ with distinguished uniformizer $p_O=u(O)_{i(O)}$, finite chart $A_O$, and exponent $C_O$.
In particular $p_O^{C_O}b\in O$.
The source uses the relative-DVR result for adapted bases to verify all DVR hypotheses of the preceding separation theorem.

For the given nonnegative exponent $e$, form the finite sets
$$
\Psi_O=\{\beta^e/p_O^j:\ \beta\in\{1\}\cup A_O,\ 0\le j<C_O\}.
$$
The range of exponents is a strict initial segment.
Each set is finite as the image of a product of finite sets.
Use the separation theorem at $O$ to obtain $\rho_O$ of value one there such that $\rho_O\psi$ is integral at every other zero-weight test ring for $\psi\in\Psi_O$.
The union
$$
\Phi=\bigcup_{O\in\mathcal G_0}\rho_O\Psi_O
$$
is finite.
Apply the common-multiplier result to $\{1\}\cup\Phi$.
This supplies a degree $m>0$ and $t_0\ne0$ with adapted factor-one bounds for all the required products.
The construction is valid if there are no zero-weight test rings: the union is then empty.

#### The finite-dimensional invariant-submodule contradiction

At this fixed degree $m$, define a submodule $V$ by the tests
$$
t\in V\quad\Longleftrightarrow\quad
\forall U\in\mathcal G,\ \forall\phi,\ 
[\phi=1\ \lor\ (\mu(U)\ne0\land\phi\in\Phi)]
\ \Longrightarrow\
w964983(U,D,m-\lceil m/\mu(U)\rceil,m,\phi t,1).
$$
This is the submodule defined in lines 121–125.
The zero condition uses the zero tuple as a local witness.
Addition follows from the local addition rule at equal degrees after distributing multiplication by $\phi$ and the uniformizer twist.
Closure under scalars follows from integrality of the base field at each test ring.
The element $t_0$ belongs to $V$ by its common control, and is nonzero.
The test with $\phi=1$ at every ring implies membership in $R_m$ by the converse hypothesis.
Thus $V\subseteq R_m$, and $V$ is finitely generated since $R_m$ is finite-dimensional over the field $k$.
Suppose the asserted attaining section does not exist.
The source shows that multiplication by $b$ preserves $V$.
A nonzero finite-dimensional subspace invariant under multiplication by $b$ would make $b$ integral over $k$ by the integral-endomorphism theorem.
This contradicts transcendence of $b$.
It remains to follow the local verification of this invariance under the assumed nonexistence.

Fix $t\in V$, $U\in\mathcal G$ and a permitted multiplier $\phi$.
If $\mu(U)\ne0$, multiplication by $b\in U$ preserves the original local bound, as required.
If $\mu(U)=0$, only $\phi=1$ is permitted.
For $t=0$ the conclusion follows from the original test.
Otherwise write $U=O$ for its index in the finite zero-weight family.
The equivalent zero-weight condition gives
$$
v_O(t p_O^m)\le v_O(\Delta_D(u(O)))^m.
$$
The left side is nonzero.
Consequently the determinant on the right is nonzero as well.
The quotient $tp_O^m/\Delta_D(u(O))^m$ is a nonzero integral element of $O$.
The DVR power representation gives a natural number $j$ such that its value is $v_O(p_O)^j$.
Divide $t$ by $p_O^j$ to obtain exact equality:
$$
v_O\bigl((t/p_O^j)p_O^m\bigr)=v_O(\Delta_D(u(O)))^m .
$$
In particular $t/p_O^j$ satisfies the local zero-weight bound at $O$.

If $j\ge C_O$, then $p_O^j b$ is integral at $O$, because $p_O^{C_O}b$ is integral and $p_O\in O$.
Multiply the last local bound by $p_O^j b$.
It gives the local bound for $bt$, proving the needed invariance at that test ring.
If $j<C_O$, instead set
$$
t_*=\rho_O t/p_O^j.
$$
Its value equality at $O$ persists since $v_O(\rho_O)=1$.
We will prove global adapted control of $t_*$ with factor $H_{A_O}^{-e}$.
The chosen chart and the exact equality will then give the asserted attaining section, contradicting the nonexistence hypothesis.

At any relative DVR $U$, choose a nonzero element $\beta$ of $\{1\}\cup A_O$ attaining the height $H_{A_O}(U)$.
The multiplier $\psi=\beta^e/p_O^j$ belongs to $\Psi_O$ because $j<C_O$.
Consider the element $\rho_O\psi t$.
At every test ring with nonzero weight it has the factor-one local bound by the definition of $V$, since $\rho_O\psi\in\Phi$.
At the zero-weight test ring $O$ it is $(t/p_O^j)\rho_O\beta^e$.
Both $\rho_O$ and $\beta$ belong to $O$.
Thus the attaining local bound for $t/p_O^j$ gives the factor-one bound for this product.
At any other zero-weight test ring, the separation property makes $\rho_O\psi$ integral.
Use the original test for $t$ and multiplication by that integral element.
Consequently $\rho_O\psi t\in R_m$.
Membership implies its global adapted factor-one control at $U$.
Multiply by $\beta^{-e}$, whose valuation is $H_{A_O}(U)^{-e}$.
This produces adapted control for $t_*$ at $U$ with that precise factor.
As $U$ was arbitrary, the proof of v537254 in lines 150–162 is complete: this $t_*$ contradicts the assumed nonexistence of an attaining section.
Therefore all tests for $bt$ would have held under that assumption, completing the invariant-submodule contradiction.

The wrapper w996693 in [P.M16515 8–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16515.lean#L8-L17) supplies the hypotheses of this abstract argument from the original section problem.
The finite-testing theorem w455496 gives $\mathcal G$, adapted chart data, finiteness of the zero-weight part and the sufficient local tests.
The weighted-section properties w605964 give finite generation and the membership equivalence for $R_m=w608293(D,\mu,m)$.
The original positive-degree witness supplies the common-multiplier property through w641148.
The theorem w383113 supplies the unique adapted-place charts, extending the given integral finite set.
Finally a transcendental member of the tuple $b$ is integral whenever the weight is nonzero, by the prescribed weight condition.
Thus w996693 proves w243879 with exactly the chart condition w219439, the height factor and the attained determinant value.
The finite-testing and unique-chart theorems are used as published inputs.

#### Auxiliary comparisons used to lift from the residue field

The helper w661860 in [P.M05774 17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L17-L19) says that a local bound on $g\pi^r$ implies the bound on $g\pi^{r'}$ whenever $r\le r'$.
The same integral determinant witness works because $v_O(\pi)<1$.
The converse is not asserted.
A more precise extraction in lines 20–27, v675756, assumes
$$
w588642(D,O,m,a\Theta^m\pi^r,1),\quad
r<m,\quad v_O(a)\ge1 .
$$
It concludes $w588642(D,O,1,\Theta,1)$.
Let $v$ be the integral tuple in the original local bound and write $J=\Delta_D(v)$.
If $v_O(J)<v_O(\Theta)$, then $J/\Theta$ has value below one.
Here $\Theta$ is nonzero because its value is strictly above the nonnegative value of $J$.
The uniformizer condition gives $v_O(J/\Theta)\le v_O(\pi)$.
Thus the original bound gives
$$
v_O(a)v_O(\Theta)^m v_O(\pi)^r
\le v_O(J)^m\le v_O(\Theta)^m v_O(\pi)^m.
$$
Cancel the positive power of $v_O(\Theta)$ and use $v_O(a)\ge1$.
It follows that $v_O(\pi)^r\le v_O(\pi)^m$, contrary to $r<m$ and $0<v_O(\pi)<1$.
Hence $v_O(\Theta)\le v_O(J)$, using the same tuple.
This is exactly the degree-one bound.
The strict exponent inequality is indispensable for this implication.
The ceiling identities w141647 in lines 114–117 ensure it when the degree and weight are positive.
They also give $\lceil m/1\rceil=m$, $\lceil m/(m+1)\rceil=1$ and $\lceil m/m\rceil=1$ for $m>0$.

The helper w683317 in [P.M05774 73–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L73-L76) gives the change from the original frame $D$ to the frame $E$ dual to a new basis $u$.
The determinant $J=\Delta_D(u)$ is nonzero and the local condition for $g$ in $D$ at degree $m$ is equivalent to that for $g/J^m$ in $E$.
Indeed the frame theorem gives $\Delta_D(v)=J\Delta_E(v)$ for each tuple $v$.
Divide both sides of the local valuation inequality by the positive value of $J^m$.
The same integral tuple then supplies either implication.

For the construction of the degree-$(m+1)$ section, the inverse-coordinate estimate w826084 in [P.M05774 77–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L77-L88) is needed.
In a frame $E$ dual to $u$, suppose $H\ge1$ bounds the values of every coordinate of $u$ at a relative DVR.
For any uniformizer $\pi$ and any index $i$ one has
$$
w588642(E,O,1,u_i^{-1}\pi,H^{|\sigma|}).
$$
The original Jacobian dichotomy gives either unrestricted degree-one control with factor one or an adapted basis $v$ with a distinguished coordinate.
In the unrestricted branch enlarge the factor from one to $H^{|\sigma|}$.
In the adapted branch the uniformizer value is bounded by the value of the distinguished coordinate of $v$.
The adapted-basis estimate for the determinant of $u$ in the frame dual to $v$, together with change of frame and $\Delta_E(u)=1$, bounds the value of $\pi$ by the value of $\Delta_E(v)$ times the product of the values of the $u_j$.
Use $v$ as the degree-one witness.
Multiplication by $u_i^{-1}$ cancels the factor for that coordinate because all coordinates are nonzero.
The remaining product of values is bounded by $H^{|\sigma|}$.
This proves the estimate without assuming that $u$ itself is adapted at the test valuation.

Let $A$ contain every $u_j$ and suppose not all of $A$ belong to the ring.
Use $H=H_A(O)$ in the preceding estimate.
If $g\pi^r$ has degree-$m$ control with factor $H^{-(|\sigma|+1)}$, multiply by the degree-one bound for $u_i^{-1}\pi$.
The factors combine to $H^{-1}$.
Because some $a\in A$ is nonintegral, its value is above one and its inverse has value below one.
Thus $H^{-1}\le v_O(a^{-1})\le v_O(\pi)$, by the height inequality and uniformizer maximality.
Multiply by $\pi^{-1}$ and use the scalar rule to enlarge the factor to one.
The resulting element is $gu_i^{-1}\pi^r$ at degree $m+1$.
This is the correction w319538, lines 102–113, with the uniformizer exponent unchanged.
It handles precisely the test rings at which the chart generators are not all integral.

The finite residue-generator lemma w558204 in [P.M05774 90–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L90-L101) chooses for each valuation ring a finite set $T$ of integral elements.
If there is no adapted basis for the ring, the further requirement is vacuous and $T$ can be empty.
Otherwise the adapted-basis theorem gives finite generation of its residue field over $k$.
Use the canonical residue map and the induced algebra structure on the residue field.
Choose a finite generating set there and lift each generator to the ring using surjectivity.
The images of the lifted finite set generate the residue field.
This choice works for every adapted basis subsequently used at that ring; it is made before the attaining section is selected.

#### Choosing the weights and obtaining an exact leading residue

Return to v017346, [P.M29583 13–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29583.lean#L13-L42).
Define the weight function by the three branches
$$
\mu(O)=
\begin{cases}
0&\text{some }b_o\notin O,\\
1&\text{all }b_o\in O,\ w588642(D,O,1,\Theta,1),\\
w&\text{all }b_o\in O,\ \neg w588642(D,O,1,\Theta,1).
\end{cases}
$$
The positive weights are at most $w$ because $w>0$.
For a relative DVR containing $\Theta$, every $b_o$ and all original basis coordinates $z_j$, the tuple $z$ witnesses the degree-one bound for $\Theta$ since its Jacobian is one.
Hence the finite set of these elements witnesses the generic-multiplicity-one condition.
Each $b_o\Theta^w$ belongs to $R_w(D,\mu)$.
When all $b_o$ are integral and the degree-one bound for $\Theta$ holds, use its $w$th power and multiply by $b_o$, with no twist because the weight is one.
When the weight is $w$, this follows directly from the given uniform level control.
When the weight is zero, enlarge the uniformizer exponent using w661860.
These three cases verify the membership equivalence at every relative DVR and uniformizer.

The index type $\sigma$ is nonempty because its cardinality is $d+1$.
One of the given ratios is transcendental and in particular nonzero, so $b_{\rm none}\ne0$.
The given basis of ratios and the common nonzero multiplier $b_{\rm none}\Theta^w$ now form a witness of degree $w$ for these weights.
Indeed multiplying this common multiplier by each ratio gives $b_{\rm some(j)}\Theta^w$.
At least one $b_o$ is transcendental over $k$, since if all were algebraic their ratios would be algebraic.
For each valuation ring choose the finite residue-generator set $T$ as above.
Apply w243879 with the height exponent $|\sigma|+1$ and these finite sets.
It returns a zero-weight place $O$, adapted basis $u$, distinguished uniformizer $p=u_i$, a finite chart $A$ containing $T(O)$ and all the chart coordinates, a positive degree $m$, and an element $t_0$ satisfying
$$
w141995(D,\mu,m,H_A^{-(|\sigma|+1)},t_0),\qquad
v_O(t_0p^m)=v_O(\Delta_D(u))^m .
$$
Moreover if a relative DVR $U$ contains $A$ and $v_U(p)=1$, then $\mu(U)=1$.
The chart is the unique adapted place specified by w219439; this property is kept when invoking the residue-bound theorem below.

Choose the dual frame $E$ for $u$ and write $J=\Delta_D(u)\ne0$.
The adapted-basis theorem supplies the relative DVR property, residue basis and finite-generation statements.
Use the previously chosen residue field $S$ and residue map $\varphi:O\to S$ with the images of $T(O)$ generating $S$.
The residue basis consists of the images of all $u_j$ with $j\ne i$.
Choose a dual frame $\Delta$ on $S/k$ for this basis.
Its cardinality is $d$.
Divide by the frame determinant power and put $t=t_0/J^m$.
The change-of-frame equivalence gives the same adapted control in $E$ for $t$, with factor $H_A^{-(|\sigma|+1)}$.
The attained value at $O$ is now exactly $v_O(p^m t)=1$.
In particular the scaled element is integral and has nonzero residue.

For each $a$ in $\{1\}\cup A$, multiply by $a$.
At any test ring the value of $a$ is at most $H_A$.
Since $H_A\ge1$ and $|\sigma|+1\ge2$, the resulting factor is at most $H_A^{-1}$.
Thus $at$ satisfies the hypothesis of the original residue-bound theorem w783174.
Invoke it for the finite family indexed by $\operatorname{Option}(A)$, with $a=1$ at none and $a$ the chart element at some.
This yields a residue of each $p^m at$ with uniform level control of degree $m$ in the frame $\Delta$.
It also supplies local conditions at all relative DVRs different from $O$: control of $at$ with constant weight $m$, and degree-one control of $p^{-1}$ at those containing $A$.
These are the two outputs used in the next weight correction.

#### Correcting the weights and supplying consecutive degrees

The proof does not use $\mu$ directly for the later compression.
Instead in [P.M29583 61–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29583.lean#L61-L91) define
$$
\nu(U)=
\begin{cases}
1&\mu(U)=1,\\
0&U=O,\\
m+1&\text{otherwise}.
\end{cases}
$$
These cases are compatible because $\mu(O)=0$.
In particular $\nu(O)=0$ and all other weights are positive.
For every $a\in\{1\}\cup A$, the element $at$ has adapted control in $E$ for $\nu$ at degree $m$ with factor one.
At rings where $\mu=1$ or at $O$, enlarge the previous height factor to one and the weight is unchanged.
At every remaining ring, the new weight is $m+1$, so the exponent is $m-1$.
The constant-weight-$m$ output of w783174 has exactly the same exponent, since both ceiling divisions are one.
This checks the third branch.

A further section of degree $m+1$ is $tp^{-1}$.
At $O$ use the tuple $u$, which is integral and has determinant one in $E$.
The new weight is zero.
For any uniformizer $\pi$ the value of $tp^{-1}\pi^{m+1}$ is at most the value of $tp^m$, which equals one.
This gives the desired local bound there.
At every other ring the new exponent is $m+1-\lceil(m+1)/\nu(U)\rceil$.
It is at least both of the exponents $m-\lceil m/\mu(U)\rceil$ and $m-\lceil m/\nu(U)\rceil$.
For $\mu(U)=1$ the two smaller exponents are zero.
For $\mu(U)\ne1$ the new weight is $m+1$ and the new exponent is $m$.
Both smaller exponents are at most $m$ by natural-number subtraction.
If all elements of $A$ are integral at $U$, multiply the bound for $t$ with weight $\nu$ by the degree-one bound for $p^{-1}$ from w783174.
Then enlarge the uniformizer exponent to the required one.
If some chart element is nonintegral, use w319538 with the original height factor $H_A^{-(|\sigma|+1)}$ for $t$ and then enlarge the exponent from the $\mu$ exponent.
These arguments prove the degree-$(m+1)$ adapted bound with factor one at all test rings.

Write $\beta_a=\varphi(p^m at)$, with $\beta_{\rm none}$ corresponding to $a=1$.
The residue map is local, and for an integral element the residue is nonzero if and only if its value is one (w880434).
Therefore $\beta_{\rm none}\ne0$.
By the membership equivalence, every $\beta_a$ lies in the residual graded space w398963 at degree $m$ for the weight $\nu$.
The element $\beta_{\rm none}$ also lies in the residual space at degree $m+1$ because
$$
p^{m+1}(tp^{-1})=p^m t.
$$
This is the same nonzero residue in two consecutive degrees.
Every $\beta_a$ has uniform level control at degree $m$ for the residual frame $\Delta$ from the earlier residue theorem.
Moreover $\beta_a/\beta_{\rm none}=\varphi(a)$ for each chart element $a$ by multiplicativity and nonzero denominator.
Since $T(O)\subseteq A$ has residue images generating $S$, the ratios of the tuple $\beta$ generate $S$.
The generating condition remains true for any set containing the range of $\beta$.
This verifies all the residue-space properties in lines 92–105, before applying the induction hypothesis.

#### Induction in dimension d and compression of the residual degree

Use the canonical weight function w841755 for the tuple $\beta$ and degree $m$ in the residual frame.
By w605964 it is positive, satisfies the finite-exception condition and makes each $\beta_a$ a degree-$m$ section.
The section space is nonzero because it contains $\beta_{\rm none}$.
Its ratios generate $S$, so the algebraicity clause of w605964 gives a positive-degree basis witness at $m$.
The dimension of $S/k$ is $d$, since the residue basis is indexed by the complement of $i$ in a type of size $d+1$.
Apply the lower-dimensional induction hypothesis v413262 False $d$ $B$.
It yields a positive degree $n\le B$, a transcendence basis $y_j$ of $S/k$, and a nonzero multiplier $g$ such that $g,gy_j$ lie in the degree-$n$ residual-frame sections for the canonical weight.
No relative algebraic closedness assumption is introduced.

The original residue-power lifting theorem w745613 now applies.
Its hypotheses include the local map, the adapted bases, the zero weight $\nu(O)$, the degree-$m$ tuple $\beta$ with generating ratios and uniform control, and the nonzero residue at degree $m+1$.
Its conclusion gives $c\ne0$ and an additive degree offset $a_0$ so that for every power $L$, multiplication by $c$ maps the $L$th power of the span of the tuple $(g,gy_j)$ into the residual space at degree $a_0+nL$.
The source keeps the same multiplier for all powers.
The span-product lemma w066715, [P.M05774 33–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L33-L41), shows that
$$
g^L P\in\operatorname{span}_k\{g,gy_j\}^{\,L}
\quad\text{if }P\in\operatorname{span}_k\{1,y_j\}^{\,L}.
$$
For a single factor the containment follows from the product of the singleton span of $g$ with the span of $1$ and the coordinates.
Raise the containment to the power $L$ and use membership of $g^L$ in the power of the singleton span.
Thus the lifting result supplies exactly the power containment required by w496632, the published residual degree-compression theorem.
That theorem also requires positive weights away from $O$ and nonzero residual sections at degrees $m,m+1$, already verified.
It yields $h\ne0$ with $h,hy_j$ in the residual space at degree
$$
N=(d+3)n+1.
$$
The degree bound $n\le B$ and positivity of $n$ give
$N\le(d+3)B+1\le(d+4)B$.
Both w745613 and w496632 remain invocations of the original proofs here.
No direct bound on the intermediate offset $a_0$ or on $m$ is required for the final estimate.

#### Lifting the residual ratios and proving the two local clauses

By definition of the residual space, choose a lift $G_j$ in the degree-$N$ section space for $\nu$ and an element $x_j\in O$ such that $p^N G_j=x_j$ and
$$
\varphi(x_i)=h,\qquad
\varphi(x_j)=hy_j\quad(j\ne i).
$$
In particular $v_O(x_i)=1$ and $x_i\ne0$.
The common nonzero denominator $(p\Theta/J)^N$ defines the output tuple
$$
f_j=\frac{x_j}{(p\Theta/J)^N}.
$$
For every relative DVR $U$ and uniformizer $\pi$, adapted membership of $G_j$ in the frame $E$ and the change-of-frame equivalence yield
$$
w588642(D,U,N,f_j\Theta^N\pi^{N-\lceil N/\nu(U)\rceil},1).
$$
Indeed $f_j\Theta^N=G_jJ^N$ by the lift identity and nonzero denominator.
This is the uniform bound fa in lines 131–135.

There is some input coordinate $b_o$ nonintegral at $O$, since $\mu(O)=0$.
Apply the degree-one extraction v675756 to its original positive-degree uniform bound.
The exponent is strictly below $w$, and its value is above one.
Consequently $\Theta$ satisfies the degree-one local bound in $D$ at $O$.
Transfer to the frame $E$ to get the bound for $\Theta/J$.
The adapted-basis criterion at $u$ and $\Delta_E(u)=1$ show $v_O(\Theta/J)\le1$.
As $v_O(p)<1$, the denominator of $f_i$ has value strictly below one.
Using $v_O(x_i)=1$ gives $v_O(f_i)>1$.
The ratios $f_j/f_i=x_j/x_i$ for $j\ne i$ are integral at $O$ because the denominator $x_i$ has value one.
Their residues equal $y_j$ by the two lift equations and $h\ne0$.

The lifting criterion w933405, [P.M05774 44–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L44-L71), now gives the transcendence basis property.
For any nonzero polynomial in the ratios over $k$, evaluate it in the valuation ring.
Polynomial induction and compatibility of the residue map with scalars identify its residue with evaluation at the independent tuple $y_j$.
That residue is nonzero, so every such nonzero polynomial evaluation has value one.
This proves independence of the ratios.
The element $f_i^{-1}$ has value strictly below one.
If it were algebraic over the field of the ratios, clearing denominators of an algebraic relation gives a nonzero element of the algebra of the ratios equal to $f_i^{-1}$ times an element of the algebra generated by the ratios and $f_i^{-1}$.
The latter algebra is integral in the valuation ring.
The nonzero element of the ratio algebra would have value one on the left, and value strictly below one on the right, a contradiction.
Therefore adjoining $f_i^{-1}$ to the independent ratios gives an independent tuple of full cardinality.
It is a transcendence basis by the original dimension.
The field generated by all $f_j$ contains the ratios and $f_i^{-1}$.
Thus $K$ is algebraic over that generated field.
The cardinality of the tuple of $f_j$ is again the dimension, so it is itself a transcendence basis.

Finally check w391041.
At every relative DVR $U$ where an output coordinate has value at least one, the first clause follows from fa by increasing its uniformizer exponent to $N$, which is the exponent for weight zero.
For the second clause also suppose all input coordinates $b_o$ belong to $U$.
Then $\mu(U)>0$ by construction and $U\ne O$.
Consequently $\nu(U)>0$.
Choose a uniformizer of $U$; the DVR existence lemma w405995 provides it.
The exponent $N-\lceil N/\nu(U)\rceil$ is strictly below $N$.
Apply v675756 to fa using $v_U(f_j)\ge1$ to obtain the degree-one bound for $\Theta$.
Together with integrality of all the input coordinates this forces $\mu(U)=1$, hence $\nu(U)=1$.
Now the exponent in fa is zero, so fa itself gives the required untwisted degree-$N$ local bound.
This proves both clauses and completes v017346 with the exact degree bound.
The use of an attaining zero-weight place and the later correction of the other weights are what allow the same output basis to satisfy both conditions.

See [uniformizer twists and the attaining section](../Edition/P/UniformPoints/U/UniformizerTwistsAndLocalSections.lean#L17-L167),
[the local-section assembly](../Edition/P/UniformPoints/L/LocalSectionCriteriaAssembly.lean#L13-L22),
[the adapted-basis comparison helpers](../Edition/P/UniformPoints/A/AdaptedBasesAndValuationBounds.lean#L20-L123),
and [the residue induction and lifted output basis](../Edition/P/UniformPoints/C/ControlledResidueBoundAssembly.lean#L18-L158).

### The arithmetic input: exceptional numbers and their generated field

The exceptional-field estimate invoked in the rational-model argument
is proved in P.M09050, using the integer-polynomial and number-field
estimates of P.M99008. Here write $T_j(g)$ for the original arithmetic
growth function `T j g`, not for the function $U(j,g)$ used for
the later uniform bounds.

**Integer polynomials in one variable.**
In [P.M99008 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L8-L22), define
$$
L(p)=\sum_{i\in\operatorname{supp}p}|p_i|
$$
for $p\in\mathbb Z[X]$.
The algebra equivalence between univariate polynomials and
multivariate polynomials on the singleton variable set identifies
the coefficient at exponent $i$ with the coefficient at the
finitely supported exponent whose only value is $i$.
The support correspondence is a bijection; hence the coefficient
absolute-value sum is unchanged (`w418779`).
For the same reason the bound on total degree of the multivariate
polynomial is exactly the bound on the univariate natural degree
(`w917819`).
The proof includes the zero polynomial: both degree bounds are
verified using the absence of nonzero coefficients beyond the bound.
Evaluation at the singleton tuple with value $a$ equals ordinary
univariate evaluation at $a$ (`w954094`).

Consequently [P.M09050 14–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L14-L18)
gives the following characterization of the source's predicate
`w536022` (reading `IsExceptionalNumber`):
$$
a\in S_g\quad\Longleftrightarrow\quad
\exists p\in\mathbb Z[X]\setminus\{0\},\
\deg p\le g,\ L(p)\le2^g,\ p(a)=0.
$$
The equivalence preserves nonzeroness, the degree condition, the
coefficient sum and the evaluation identity in both directions.
In particular this is not a condition requiring the minimal
polynomial of $a$ to be monic over the integers.
For the source's separate size predicate `v074912`,
the certificate instead bounds each coefficient in absolute
value by $g$, as well as the degree by $g$.
The support contains at most $g+1$ exponents.
The inequality $(g+1)g\le2^{g+2}$ is proved by induction
in [P.M99008 23–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L23-L29).
Thus such a certificate gives $L(p)\le2^{g+2}$,
and hence membership in $S_{g+2}$ (`w324344`).
This explains the two-unit budget enlargement rather than
identifying the two size predicates.

**Bounding all the exceptional numbers at once.**
In [P.M09050 20–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L20-L36),
the earlier bounded-polynomial count `w074208` gives
a finite family of all bounded integer polynomials in the
singleton variable, including the zero polynomial if it
satisfies the size predicate.
After identifying them with univariate polynomials, take
the union of their finite sets of algebraic roots and
filter this union by membership in $S_g$.
The root multiset of the zero polynomial in Lean is empty;
this use of root multisets does not identify its actual
zero locus with a finite set.
Every element of $S_g$ occurs in the union because its
certificate is nonzero.
Conversely the final filter ensures that every element
retained belongs to $S_g$.
For each polynomial the cardinality of the root finset is
at most the cardinality of its root multiset, hence at most
its natural degree, which is at most $g$.
The bound on the number of polynomials is compared with
$T_9(g)$ in line 25 using the earlier growth identities.
Multiplication by $g$ is absorbed into $T_{10}(g)$ by
the indexed growth rule in line 29.
Thus `w361913` gives a finset $s$ with
$$
S_g=s,\qquad |s|\le T_{10}(g).
$$
It does not enumerate only irreducible certificates;
repeated roots and roots common to different polynomials
cannot increase the upper bound.

**Bounds on a leading-coefficient multiple of a root.**
Write $d=\deg p$ and $c=p_d$ for a nonzero integer polynomial.
The leading coefficient belongs to the support, so
$|c|\le L(p)$ by a single term of the coefficient sum
([P.M99008 30–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L30-L32)).
If $z$ is a complex root of $p$, the estimate
`v485831` in [33–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L33-L47) is
$$
|cz|\le L(p).
$$
When $|z|\le1$, use the leading-coefficient bound directly.
Otherwise $|z|>1$ and the root equation gives
$$
cz^d=-\sum_{i\in\operatorname{supp}p,\ i\ne d}p_i z^i.
$$
Each exponent on the right satisfies $i+1\le d$.
Multiply the triangle inequality by $|z|$ and compare
each resulting power $|z|^{i+1}$ with $|z|^d$.
After cancelling the positive common power $|z|^d$,
the result is bounded by the sum of the absolute values
of the nonleading coefficients, hence by $L(p)$.
The two cases avoid any division by $z$ when $z=0$.

For a root $x$ in a number field $F$, the element $cx$ is
integral over $\mathbb Z$ by the leading-coefficient
integrality theorem used at [P.M99008 60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L60-L60).
Every complex embedding $\phi$ sends the root equation to
the same integer polynomial evaluated at $\phi(x)$.
Applying the preceding estimate gives
$|\phi(cx)|\le L(p)$ (line 61).
Both the integrality and the conjugate bound concern $cx$;
the root $x$ itself is not assumed integral.

**Height of a root of an integer polynomial.**
In [P.M99008 64–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L64-L87), assume
$L(p)\le2^g$ and put $D=[F:\mathbb Q]$.
The source writes $x$ as the ratio of the integral pair
$(cx,c)$, using $c\ne0$.
The projective multiplicative height formula for this pair
has one local maximum at each place.
At each finite place both entries have absolute value
at most one by integrality.
At each infinite place both entries have absolute value
at most $2^g$: for $cx$ use the conjugate estimate,
and for $c$ use the leading-coefficient estimate.
The sum of the infinite-place multiplicities is $D$.
The finite-place product is at most one, so
$$
\operatorname{mulHeight}_1(x)\le(2^g)^D.
$$
Taking logarithms, the proof uses $\log 2<0.9$ (a consequence of `Real.log_two_lt_d9`) and
nonnegativity of the natural budgets to obtain
$$
\operatorname{logHeight}_1(x)\le(g+1)D.
$$
This is the field-dependent height appearing in the
number-field calculation. Dividing by the positive degree $D$
gives the normalized height bound for the exceptional number.
The polynomial certificate defines membership in the exceptional set.

**Bounding the degree of a field generated by a finite root set.**
In [P.M99008 48–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L48-L58),
`v301926` takes a finite set $s$ of elements of an
extension of $\mathbb Q$. Each has a nonzero annihilating
polynomial over $\mathbb Q$ of degree at most $g$.
The proof inducts on the finset.
For the empty set the generated field is $\mathbb Q$,
of dimension $1=g^0$.
For an insertion $z$ not already in $s$, the generated field
is the supremum of $\mathbb Q(z)$ and $\mathbb Q(s)$.
The degree of $\mathbb Q(z)$ is the degree of the minimal
polynomial of $z$, at most the degree of the given
nonzero annihilating polynomial.
The degree of the supremum is bounded by the product of
the two degrees.
Together with the induction hypothesis this gives
$$
[\mathbb Q(s):\mathbb Q]\le g^{|s|}.
$$
The argument does not assert equality or disjointness of
the fields generated by the individual elements.

Now in [P.M09050 76–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L76-L95),
choose an integer certificate $p_a$ for each $a\in S_g$.
Mapping coefficients into $\mathbb Q$ preserves nonzeroness
by injectivity and gives a rational annihilating polynomial
of degree at most $g$.
The exceptional field $F_g=\mathbb Q(S_g)$ is finite
dimensional, by adjoining the finitely many algebraic elements.
The previous degree bound and $|S_g|\le T_{10}(g)$ give
$[F_g:\mathbb Q]\le T_{12}(g)$ through the growth comparison
at line 87.
The source installs the number-field structure of $F_g$
at this point, before using its heights and discriminant.
The certificate for $a$ also vanishes on the corresponding
element of $F_g$: evaluation commutes with inclusion into
$\overline{\mathbb Q}$, and that inclusion is injective.
Using the height estimate just proved and the normalized
height identity in line 89 yields $h(a)\le g+1$ for $a\in S_g$.

**Converting a normalized height bound back to a certificate.**
For [P.M09050 37–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L37-L42),
`v602423` bounds $|\phi(x)|$ for any complex embedding
by $\operatorname{mulHeight}_1(x)$.
In the product formula for the affine height, the factor
at the infinite place associated to $\phi$ dominates
$|\phi(x)|$ (its multiplicity is positive).
Every other factor is at least one, so the whole product
dominates that one factor.
In [43–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L43-L70), let
$D=[F:\mathbb Q]\le T_{12}(g)$ and suppose
$\operatorname{logHeight}_1(x)\le gD$.
Exponentiate and use $\exp(1)<3$ to get
$$
\operatorname{mulHeight}_1(x)\le H=3^{gD}.
$$
The source bounds $H$ in its indexed growth system
at level three relative to $T_{12}(g)$.
The denominator-clearing theorem for affine height gives
a positive natural integer $n\le H$ with $nx$ integral.
For each complex embedding,
$$
|\phi(nx)|=n|\phi(x)|\le H^2.
$$
Apply the integral minimal-polynomial estimate
`v182749` of [P.M20502 126–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20502.lean#L126-L133):
for an integral element all of whose conjugate norms
are bounded by $B\ge1$, its integer minimal polynomial
has degree at most $D$ and each coefficient is bounded
by $B^D D^D$.
Here use $B=H^2$ and write $q=\minpoly_{\mathbb Z}(nx)$.
The source chooses
$$
p(X)=q(nX).
$$
It is nonzero: its coefficient in the degree of the monic
polynomial $q$ is $n^{\deg q}\ne0$.
It vanishes at $x$ by composition of evaluation.
For indices above $\deg q$ its coefficients are zero.
For other indices the coefficient identity gives
$|p_j|=|q_j|n^j$.
The estimates used at lines 66–70 therefore give
$$
|p_j|\le (H^2)^D D^D H^D.
$$
The indexed product and power comparisons absorb this
expression into $T_{19}(g)$, also bounding the degree
by $T_{19}(g)$. This produces a certificate with
the separate coefficientwise size predicate.

In the assembly [P.M09050 98–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L98-L99),
take $x\in F_g$ with normalized height at most $g$.
Multiplication by the positive degree of $F_g$ gives
the required field-dependent logarithmic-height hypothesis.
The preceding lemma produces the size-$T_{19}(g)$ certificate;
the coefficient-sum conversion enlarges the size by two,
and the growth comparison in line 99 gives
membership in $S_{T_{20}(g)}$.
This implication is restricted to elements of $F_g$.
It is not a uniform degree bound on arbitrary algebraic
numbers of small normalized height.

**The discriminant bound for the generated field.**
The remaining input is `w739387` of
[P.M99008 88–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L88-L109).
Take a number field $F$ of degree $D$, a finite family
$w_0,\ldots,w_{N-1}$ of integral elements, and assume
agreement on all $w_j$ forces two complex embeddings
to coincide. Suppose all conjugates of the $w_j$ have
norm at most $h$, and $N,h,D\le t$, $14\le t$.

The primitive-element input
[P.M20502 67–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20502.lean#L67-L89)
supplies an integral generator $\zeta$ for $F/\mathbb Q$
with
$$
|\phi(\zeta)|\le N(D^2N+1)^N h
$$
for every embedding.
To see the bound, for each ordered pair of distinct
embeddings $\phi,\psi$ the polynomial
$\sum_j(\phi(w_j)-\psi(w_j))Y^j$ is nonzero by separation.
The product over distinct pairs is nonzero and has
degree at most $D^2N$.
Choose an integer $a$ in $0,\ldots,D^2N$ outside its roots.
Then $\zeta=\sum_j a^j w_j$ is integral and its values
under different embeddings are distinct.
The primitive-element criterion gives $\mathbb Q(\zeta)=F$,
and the triangle inequality gives the stated bound.
The proof only needs separation of embeddings, not that
the $w_j$ form a basis.

Using $N,h,D\le t$, the elementary power-of-two estimates
at lines 91–96 bound the conjugates of $\zeta$ by
$$
2^{\,t+(3t+1)t+t}.
$$
Take the power basis $1,\zeta,\ldots,\zeta^{D-1}$.
Each entry is integral, and its conjugates are bounded by
$B=2^{(t+(3t+1)t+t)t}$.
The determinant input
[P.M20502 91–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20502.lean#L91-L124)
bounds the absolute value of the discriminant of this
power basis by $D!(DB^2)^D$.
Indeed the trace of each product of two basis elements
is bounded by $DB^2$ using the sum over embeddings.
The trace matrix is nonsingular because the elements
form a rational basis. Expanding the determinant gives
the factorial bound. Choose a $\mathbb Z$-basis of the ring
of integers and let $A$ be the matrix whose columns are the
coordinates of the powers of $\zeta$ in this basis. The entries
of $A$ are integers, so the power-basis discriminant is
$\det(A)^2$ times the field discriminant. This proves the
required divisibility even if the powers span a proper sublattice.
With $D\le t$ and $t\ge14$, the elementary inequalities
at [P.M99008 104–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L104-L109)
absorb the determinant estimate into $2^{t^5}$.
The result is $|\operatorname{disc}F|\le2^{t^5}$.

In [P.M09050 106–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L106-L113),
apply this to $F=F_g$ with the finite list of integral elements
$w_a=\operatorname{lc}(p_a)a$ indexed by $a\in S_g$.
They are integral by the leading-coefficient lemma and
their conjugates are bounded by $L(p_a)\le2^g$.
If two embeddings agree on all $w_a$, they agree on every
$a\in S_g$: cancel the nonzero integer $\operatorname{lc}(p_a)$,
which both embeddings fix. Since $S_g$ generates the field,
the embeddings coincide.
The previous estimates verify the input with
$t=T_{12}(g)$, including $14\le t$.
The final growth comparison at line 110 bounds the
discriminant by $T_{20}(g)$.
The degree estimate is enlarged to $T_{15}(g)$ for
the stated exceptional-field predicate.

The remaining clauses in the assembly [P.M09050 94–105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L94-L105)
use the earlier coefficientwise-size implication, the linear
certificate $X-q$ for an integer $q$ with $|q|\le g$,
and the fixed-field theorem.
For the linear certificate the budget is $g+1$;
the case $g=0$ is handled separately since then $q=0$.
An automorphism fixing every element of $S_g$ fixes
its generated field, and conversely.
The fixed-field identity for the fixing subgroup of $F_g$
therefore shows that an element fixed by all such automorphisms
belongs to $F_g$.
These conclusions, together with the count, height,
certificate, degree and discriminant estimates, are exactly
the conjunction `w181703` in
[P.M01073 13–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M01073.lean#L13-L16).
They supply the exceptional-field and exceptional-number
bounds used in the rational model, with no assumption
that the exceptional-number set itself is a field.

See the [reading integer-polynomial bounds](../Edition/P/AdditionalResults/I/IntegerPolynomialRootAndFieldBounds.lean#L13-L114)
and [exceptional-number assembly](../Edition/P/AdditionalResults/B/BoundedAlgebraicNumberEstimates.lean#L19-L118).

### Integer elimination and closure of bounded algebraic presentations

The rational-evaluation bound used in the following polynomial closure theorem is obtained by elimination, not by a bound on the heights of the evaluated elements.
The source distinguishes two statements both named w655437 in different namespaces.
The earlier one in [P.M19391 37–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19391.lean#L37-L40) concerns integer rational expressions over an independent tuple and a tuple of bounded algebraic elements.
The later statement in P.M01073 is a six-part closure theorem over the algebraic numbers.
Its proof is w930540.v784864 in P.M69567.
The earlier proof is w456828.B.v784864 in P.M70710.
Keep these names separate when following their applications.

Write $F=\overline{\mathbb Q}$.
An integer polynomial is bounded at $g$ when its total degree is at most $g$ and the sum of the absolute values of its coefficients is at most $2^g$.
Write $A_g(y,a)$ for w854558: there is a nonzero bounded integer polynomial $H(Z,Y)$ with $H(a,y)=0$.
The predicate w117227 additionally includes the parameter-tuple cardinality bound.
Write $Q_g(w,a)$ for w913216: two bounded integer polynomials $p,q$ satisfy $q(w)\ne0$ and $q(w)a=p(w)$.
No irreducibility or monicity is required of these certificates.
For the earlier statement the structural data w889322 require independence of $y$ over $\mathbb Q$, the combined cardinality bound $|\tau|+|\kappa|\le g$, and $A_g(y,w_l)$ for each $l$.
The final six-part statement instead assumes independence over $F$, separate cardinality bounds, and the bounded presentations w117227.
The distinction accounts for the larger intermediate parameter $2g$.

#### Algebraicity and independence over the integers

The following arguments use a field $L$ of characteristic zero.
In [P.M47174 9–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L9-L18), w123946 of a set $S\subseteq L$ and an element $a$ means algebraicity of $a$ over the subalgebra $\mathbb Z[S]$.
The subalgebra need not itself be a field.
Every member of $S$ is algebraic over it by its inclusion.
The lemma w547770 proves that evaluation of an integer polynomial on a tuple of elements algebraic over $\mathbb Z[S]$ remains algebraic over it.
In the constant case use algebraicity of integer scalars.
For a sum use closure of algebraic elements under addition.
For multiplication by a variable use closure under multiplication and the hypothesis for the variable value.
The lemma w436465 identifies this predicate with membership in the closure of the algebraic-independence matroid.
Its closure transitivity gives w251559: if every member of $S$ is algebraic over $\mathbb Z[T]$, then any element algebraic over $\mathbb Z[S]$ is algebraic over $\mathbb Z[T]$.

For the option-variable equivalence of [P.M47174 19–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L19-L32), view $H$ as a polynomial in $Z$ with coefficients in $\mathbb Z[Y]$.
The evaluation identity w788286 is
$$
H(a,y)=\sum_j H_j(y)a^j.
$$
The proof uses polynomial induction, with the variable case split between the distinguished variable and the remaining variables.
Define an evaluation map from $\mathbb Z[Y]$ into $\mathbb Z[\operatorname{range}y]$ by taking the variables to the corresponding elements of that subalgebra.
Composing it with inclusion into $L$ recovers evaluation at $y$, by equality of the maps on the variables and integer constants.
Suppose $H(a,y)=0$ and some coefficient $H_j(y)\ne0$.
The polynomial in $Z$ obtained by the evaluation map into $\mathbb Z[\operatorname{range}y]$ is nonzero.
Indeed its $j$th coefficient maps to $H_j(y)$.
It has root $a$ by the preceding composition identity.
It therefore proves algebraicity over that subalgebra; this is w084747.
The nonzero evaluated coefficient need not be the leading coefficient of $H$.

A related coefficient extraction lemma v010477 is in [P.M47174 33–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L33-L42).
Suppose $y$ is independent over $\mathbb Z[\operatorname{range}u]$ and $\mu(y,u)=0$ for an integer polynomial on the two coordinate blocks.
Regard $\mu$ as a polynomial in the $y$ variables with coefficients in $\mathbb Z[U]$.
Evaluate the coefficient polynomials at $u$ in the subalgebra $\mathbb Z[\operatorname{range}u]$.
The resulting polynomial in the $y$ variables evaluates to zero by polynomial induction and compatibility of the coefficient evaluation.
Independence says that this entire polynomial is zero.
Taking any coefficient and then including into $L$ proves
$$
\mu_\alpha(u)=0.
$$
This extracts an integer relation on $u$ once a nonzero coefficient polynomial $\mu_\alpha$ has been selected before evaluation.
It does not assert that $\mu$ itself depends only on $u$.

The lemma w029846 in [P.M47174 49–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L49-L64) clears denominators of a rational multivariate polynomial $P$:
there are $d\in\mathbb Z\setminus\{0\}$ and $Q\in\mathbb Z[X]$ with $\iota_*Q=dP$.
For a rational constant take its denominator and numerator.
For a sum, multiply the two denominators and take the sum of the integer polynomials multiplied by the opposite denominators.
For multiplication by a variable keep the denominator and multiply the integer polynomial by that variable.
Thus the construction works for arbitrary variable type, not only a fixed finite box of monomials.
The implication from independence over $\mathbb Q$ to independence over $\mathbb Z$ is restriction of scalars.
For the reverse implication, a rational relation $P(u)=0$ would yield $Q(u)=0$ after clearing denominators.
Independence over $\mathbb Z$ forces $Q=0$.
Since $d\ne0$ in $\mathbb Q$, the equality $dP=\iota_*Q$ forces $P=0$.
This proves w390991.
The evaluation identity w468006 also shows that applying a ring homomorphism to a tuple transports any integer relation, keeping the identical integer polynomial and its size bound.

Two finite-rank consequences are needed in [P.M47174 43–48, 66–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L43-L81).
The matroid basis theorem v072991 selects a subfamily of a tuple that is independent over the given coefficient ring and over which every coordinate is algebraic.
It first chooses a basis of the range as a set, then an injectively indexed subfamily realizing that basis.
For w361913, if $y$ is independent over the integers and each $y_l$ lies in the algebraic closure of the range of $u$, its cardinality is at most the rank of that closure.
Closure preserves matroid rank, and the rank of the range of $u$ is at most its cardinality, itself at most $|\sigma|$.
Since independence makes $y$ injective, this proves $|\tau|\le|\sigma|$.
The conclusion concerns the lengths of the indexed tuples, even when $u$ has repeated entries.

For w604298 assume that $y$ is algebraically independent over $\mathbb Z$ and $u$ is algebraically dependent over $\mathbb Z$. We no longer assume that $y$ is algebraic over $\mathbb Z[u]$.
Choose a basis subfamily $u|_S$ over the integers and a basis subfamily $y|_T$ over $\mathbb Z[\operatorname{range}u]$.
Every $u_i$ is algebraic over the ring generated by $u|_S$.
Every $y_l$ is algebraic over the ring generated by all of $u$ and $y|_T$.
By transitivity and the identity for adjoining a union of two sets, every $y_l$ is algebraic over the ring generated by $u|_S$ and $y|_T$.
The preceding rank estimate gives $|\tau|\le |S|+|T|$.
The subfamily $S$ must be proper: otherwise independence of $u|_S$ would imply independence of $u$.
Thus $|S|<|\sigma|$, so that
$$
|\tau|<|T|+|\sigma|,\qquad
y|_T\text{ is independent over }\mathbb Z[\operatorname{range}u].
$$
Both properties will be used: the first for elimination of an augmented tuple and the second for extracting one of its coefficient polynomials.
See [reading algebraicity and independence](../Edition/P/AdditionalResults/I/IntegralAlgebraicityAndIndependence.lean#L16-L88).

#### Extracting a single relation from the uniform certificate theorem

The input v301926 called by rel is the uniform Nullstellensatz certificate, exported in the reading edition as
[degree_bound_of_annihilating_polynomials](../Edition/P/AdditionalResults/S/SupplementaryPolynomialBoundExports.lean#L18-L19).
It is obtained from effective Nullstellensatz, Noether normalization and algebraic dependence degree bounds.
The certificate parameter w429958 is
$$
D(M,k)=(k+M+3)^{4(M+2)^3}.
$$
Consider a finite family of integer equations $Y_i(C,Z)$ of size $k$ with at most $M$ auxiliary variables $Z$. The parameter index type can be arbitrary. At a parameter tuple $c_0$ in an algebraically closed characteristic-zero field the theorem supplies an integer polynomial $\mu$ and a finite family $\mathcal R$ of integer polynomials on the parameter variables.
The bound on $\mu$ is $D(M,k)-1$, and on each $r\in\mathcal R$ it is $D(M,k)$.
It gives $\mu(c_0)\ne0$ and $r(c_0)=0$ for every $r\in\mathcal R$.
For any parameter tuple $c'$ in another algebraically closed characteristic-zero field satisfying the same nonzero and zero tests, the system $Y_i(c',Z)=0$ has a solution if and only if the system at $c_0$ does.
See [the exact uniform certificate statement](../Edition/P/AdditionalResults/E/EffectiveNullstellensatzStatements.lean#L36-L41).
This input controls a constructible solvability test, rather than assuming that a projection of an algebraic set is closed.

In [P.M47174 175–185](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L175-L185), w884758 embeds a characteristic-zero domain into the algebraic closure of its fraction field.
Apply it to the integer polynomial ring on the parameter indices $\gamma$.
The images of the variables form an algebraically independent tuple $c_0$ over the integers because evaluation on the polynomial variables is the identity and the embedding is injective.
This is gen.
It is also independent over $\mathbb Q$ by w390991.
The lemma w576049 proves preservation of algebraic independence over $\mathbb Q$ by field embeddings using the integer evaluation identity and injectivity.

Now rel in [P.M70710 33–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L33-L44) assumes that in every characteristic-zero field, solvability of the auxiliary system at a tuple $c$ implies dependence of $c$ over $\mathbb Q$.
At the generic tuple $c_0$ this system cannot have a solution.
Apply the uniform certificate theorem there.
All members of $\mathcal R$ must be zero polynomials by independence of $c_0$ over the integers.
The nonzero evaluation $\mu(c_0)$ implies $\mu\ne0$.
Enlarge the size bound $D(M,k)-1$ to $D(M,k)$.
For any characteristic-zero field and any tuple $c$ admitting a solution, assume $\mu(c)\ne0$.
Embed that field into an algebraically closed extension using w884758.
The equations and the nonzero test survive under this embedding by the integer evaluation identity.
The tests from $\mathcal R$ all vanish because their polynomials are zero.
The uniform certificate therefore transfers solvability to $c_0$, contradicting independence.
Hence $\mu(c)=0$ for every such tuple, in every characteristic-zero field.
This is the full conclusion w243048; the output is a single nonzero integer polynomial uniform in the field.
See [reading rel](../Edition/P/AdditionalResults/B/BoundedPolynomialExceptionalSets.lean#L39-L50).

#### Encoding algebraic relations and rational expressions by equations

In [P.M47174 188–214](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L188-L214), choose integer polynomials $H_l(Z,Y)$ for the intermediate algebraic coordinates and numerator-denominator pairs $p_i(Y,W),q_i(Y,W)$ for the output tuple $u$.
Let $L_l(Y)$ be the leading coefficient of $H_l$ in the distinguished variable.
The system v956908 has parameter variables $U$ and auxiliary variables $Y,W,V,D$, where $V$ and $D$ supply inverses.
It consists of the equations
$$
H_l(W_l,Y)=0,\qquad L_l(Y)V_l-1=0,
$$
$$
q_i(Y,W)U_i-p_i(Y,W)=0,\qquad q_i(Y,W)D_i-1=0.
$$
The inverse equations enforce the two nonvanishing conditions.
They are needed both to make the intermediate coordinates algebraic and to express the output as a rational expression.
The exact auxiliary-variable count is $|\tau|+|\kappa|+|\kappa|+|\sigma|$.
The proof of w917026 takes any solution and reads off its $Y,W$ blocks.
An equation $ab=1$ in a field implies $a\ne0$.
Conversely, given $y,w$ satisfying the original equations and nonvanishing conditions, set $V_l=L_l(y)^{-1}$ and $D_i=q_i(y,w)^{-1}$.
The resulting auxiliary tuple solves every equation.
These two directions justify the encoding without a denominator-clearing step that could introduce extraneous zeros.

The rank lemma w376738 assumes that the encoded system has a solution at a tuple $u$ algebraically independent over $\mathbb Q$.
Each coordinate of $y$ is algebraic over the ring generated by $y$.
Each $w_l$ is algebraic over that ring by w084747, since $L_l(y)\ne0$.
Consequently $p_i(y,w)$ and $q_i(y,w)$ are algebraic over the ring by w547770.
The relation $q_i(y,w)u_i=p_i(y,w)$ with $q_i(y,w)\ne0$ implies algebraicity of $u_i$ over the same ring, by the algebraicity lemma for a product with a nonzero factor.
The rank estimate w361913 with the roles of the tuples exchanged gives $|\sigma|\le|\tau|$.
Finally lead proves that $L_l(y)\ne0$ for the actual given independent parameters $y$: $H_l\ne0$ makes its leading coefficient nonzero as a polynomial, and independence prevents that polynomial from vanishing.
See [reading the encoded system and rank bound](../Edition/P/AdditionalResults/I/IntegralAlgebraicityAndIndependence.lean#L194-L221).

The integer-size calculus used for this system is collected in [P.M70710 12–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L12-L30).
Renaming variables preserves size, and taking a coefficient in the option-variable presentation preserves size.
A variable has size one, and the constants zero and one have size zero.
The product of polynomials at sizes $g,g'$ has size $g+g'$.
Subtracting two polynomials of size $g$ has size at most $g+1$.
These are instances of the previously proved integer polynomial calculus w283160.
For a bounded exceptional relation on a subtuple, injective renaming keeps the polynomial nonzero and gives a relation on the entire tuple.
This is w336717.
For a rational expression on a subtuple, renaming both numerator and denominator transports the evaluation identity and nonzero denominator to the full tuple.
This is w179871; it does not require injectivity because nonvanishing is tested after evaluation.
A coordinate is itself a rational expression of size one, using its variable as numerator and one as denominator.

In w889322.v896483, [P.M70710 47–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L47-L58), assume structural data at $g$ and rational expressions for all $u_i$ in $(y,w)$ at $k\ge g$.
Assume $|\tau|<|\sigma|$ and the auxiliary-variable count is at most $M$.
Choose the $H_l$ from the structural data and the $p_i,q_i$ from the rational-expression hypotheses.
Each $H_l$ has size at most $k$.
The inverse equation for its leading coefficient has size at most $k+2$: taking a coefficient and renaming preserve size, multiplying by a new variable costs one, and subtracting one costs another.
The equation $q_iU_i-p_i$ has size at most $k+2$ by the same calculus.
So does the inverse equation for $q_i$.
Every system solution over a characteristic-zero field must have dependent parameter tuple $u$, because otherwise w376738 contradicts $|\tau|<|\sigma|$.
Apply rel with size $k+2$.
The actual tuple $u$ admits a solution by w917026 and lead, so the output polynomial vanishes at $u$.
Its nonvanishing and size certificate give
$$
\operatorname{Exceptional}_{D(M,k+2)}(u).
$$

The dependent-subtuple variant w889322.v616128 in [P.M70710 59–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L59-L70) assumes $Q_k(w,u_i)$ for all $i$, $g<k$, $|\sigma|\le g$, and dependence of $u$ over the integers.
Choose the subfamily $T$ given by w604298.
Apply the preceding lemma to the augmented output tuple $(y|_T,u)$.
Every $y|_T$ coordinate is a rational expression of size one in $(y,w)$.
The $u_i$ expressions are renamed from the $w$ variables.
The output length $|T|+|\sigma|$ exceeds $|\tau|$.
The number of auxiliary variables is
$$
|\tau|+2|\kappa|+|T|+|\sigma|\le3g,
$$
using $|T|\le|\tau|$, $|\tau|+|\kappa|\le g$, and $|\sigma|\le g$.
The lemma yields a nonzero integer polynomial $\mu$ of size $D(3g,k+2)$ vanishing on $(y|_T,u)$.
Use the two-block polynomial equivalence, with $y|_T$ as variables and coefficients in $\mathbb Z[U]$.
Some coefficient polynomial $C$ is nonzero because the equivalence is injective and $\mu\ne0$.
The coefficient extraction lemma v010477 gives $C(u)=0$ by independence of $y|_T$ over $\mathbb Z[\operatorname{range}u]$.
The integer polynomial calculus preserves the bound when taking this coefficient.
Thus the same bound holds for an exceptional relation on $u$ alone.
See [reading the two elimination lemmas](../Edition/P/AdditionalResults/B/BoundedPolynomialExceptionalSets.lean#L53-L77).

For the earlier closure theorem w456828.B.v784864, [P.M70710 72–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L72-L81), take the output tuple $(a,y)$ indexed by $\operatorname{Option}(\tau)$.
Its distinguished entry $a$ has a size-$g$ rational expression in $w$ by hypothesis.
The remaining entries are coordinates of $y$, represented by their variables.
Apply w889322.v896483 at $k=g+1$ and $M=2g+1$.
Indeed the auxiliary-variable count is $2|\tau|+2|\kappa|+1\le2g+1$, and the output length is $|\tau|+1$.
The resulting relation on $(a,y)$ has size $D(2g+1,g+3)$.
The explicit tower comparison in lines 78–81 bounds this by $T(8,g)$: it expands $D$ into its base and its exponent and applies the indexed addition, multiplication and power rules.
This proves $A_{T(8,g)}(y,a)$ from the structural data and $Q_g(w,a)$.
See [reading the earlier closure theorem](../Edition/P/AdditionalResults/B/BoundedPolynomialExceptionalSets.lean#L78-L87).

#### Elimination of an element satisfying a specialized polynomial

The final input requires not only rational expressions, but roots of bounded polynomials with coefficients evaluated at $w$.
The auxiliary system w419095 in [P.M69567 23–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L23-L42) has parameter tuple $(a,y)$ and auxiliary variables $W_l$, inverse variables $V_l$ and one additional inverse variable $D$.
For a chosen coefficient index $j$ of the integer relation $R(Z,W)$, it consists of
$$
H_l(W_l,Y)=0,\quad L_l(Y)V_l-1=0,
$$
$$
R(a,W)=0,\quad R_j(W)D-1=0.
$$
The count of auxiliary variables is $|\kappa|+(|\kappa|+1)$.
The equivalence w606811 shows that solvability is exactly the existence of $w$ satisfying its coordinate equations and nonzero leading coefficients, the relation $R(a,w)=0$, and $R_j(w)\ne0$.
The inverse variables are chosen as in the earlier rational-expression system, now using $R_j(w)^{-1}$ in the last position.
The distinguished index $j$ need not be the index of the leading coefficient of $R$.

In v485831 of [P.M69567 43–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L43-L59), assume the given parameters $y$ are algebraically independent over $\mathbb Q$, each $w_l$ has $A_k(y,w_l)$, and $R$ has size $k$, vanishes at $(a,w)$, and has one nonzero evaluated coefficient.
For any solution of the encoded system, the $w_l$ are algebraic over the ring generated by $y$, and $a$ is algebraic over the ring generated by $w$ by w084747 applied to $R$.
Transitivity makes $a$ algebraic over the ring generated by $y$.
The entire parameter tuple $(a,y)$ is therefore algebraic over the ring generated by $y$.
If the parameter tuple were independent over $\mathbb Q$, the rank estimate would imply $|\tau|+1\le|\tau|$, a contradiction.
Hence rel applies at size $k+2$ and at any $M\ge2|\kappa|+1$.
The bound on the encoded equations follows from the same coefficient, renaming, product and subtraction rules.
The actual given tuple has a solution by w606811, with nonzero leading coefficients of all $H_l$ furnished by lead.
The conclusion is the nonzero integer presentation
$$
A_{D(M,k+2)}(y,a).
$$
See [reading auxiliary equations and root elimination](../Edition/P/AdditionalResults/B/BoundedAlgebraicRelationElimination.lean#L28-L64).

#### Assembly of the six closure clauses

In w930540.v784864, [P.M69567 62–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L62-L83), let the ambient field contain $F$, let $y$ be independent over $F$, let $|\tau|,|\kappa|\le g$, and let every $w_l$ have a bounded algebraic presentation at $g$.
Characteristic zero follows from the embedding of $F$.
Algebraic independence over $F$ implies algebraic independence over $\mathbb Q$ by restriction to the integers and w390991.
The structural data w889322 now hold at $2g$ by the combined cardinality bound and monotonicity of the witnesses.
The proof records an indexed estimate for $2g+1+2$ at level three over $T(0,g)$.
The certificate bound lemma v602622 in lines 10–12 bounds $D(M,k)$ at indexed level $j+4+2$ if both $M$ and $k$ are controlled at level $j$.
It follows by expanding the base $k+M+3$ and exponent $4(M+2)^3$ and applying the indexed rules.
The auxiliary implication w022064 in lines 69–72 uses $M=2g+1$ and size $2g+1$ for $R$.
The root-elimination lemma and the recorded indexed estimate enlarge its output bound to $T(20,g)$.
The original cardinality bound for $y$ is also enlarged, so the result is the full predicate w117227.

For the first clause, a bounded univariate polynomial $P$ over the integer polynomial ring in $w$ is assumed nonzero after coefficient specialization and vanishes at $a$.
Some evaluated coefficient is nonzero, since otherwise extensionality of the specialized polynomial would make it zero.
Use the inverse of the option-variable algebra equivalence to express $P$ as a multivariate integer polynomial $R$.
The integer polynomial calculus controls its size, and w788286 identifies the two evaluations.
Apply w022064 with that chosen coefficient index.
For the second clause, a size-$g$ rational expression in $w$ is also one at $2g$ by monotonicity.
The earlier w456828.B.v784864 gives a presentation at $T(8,2g)$, with the exact indexed comparison in the source enlarged to $T(20,g)$.
For the third clause, if $w$ is itself independent over $F$ and $a$ has a bounded presentation over $w$, take the polynomial $H$ of that presentation as $R$.
Its leading coefficient in the distinguished variable does not vanish at $w$ by algebraic independence over $\mathbb Q$ and lead.
Use the degree of $H$ in the distinguished variable as the coefficient index in w022064.
This produces the bounded presentation over $y$ at $T(20,g)$.

For the fourth clause suppose $w$ is dependent over $F$.
The source uses algebraicity of $F$ over the integers to extend independence from the integers to $F$; hence $w$ must already be dependent over the integers.
Use w889322.v616128 with structural size $2g$, rational-expression size $2g+1$, and output tuple $w$.
Its coordinate expressions are the variables themselves.
The required strict inequality $2g<2g+1$ holds even at $g=0$.
The parameter $3(2g)$ in the certificate is controlled by the indexed product rules used in line 77.
The output exceptional relation enlarges to $T(20,g)$ by v602622 and the tower comparison.
This is a relation on $w$ alone, not on the combined tuple.

For the fifth clause, when $1\le g$, the element $y_t$ has the relation $X_{\mathrm{none}}-X_{\mathrm{some}(t)}$.
The two variable indices are distinct, so injectivity of the variable map makes their difference nonzero.
The total degree is at most one and the coefficient sum at most two: this is the size-one estimate w884470.
Evaluation is zero by the definition of the tuple.
Enlarge the size to $g$, keeping the original bound on $|\tau|$.
For the sixth clause, an exceptional constant $c$ over $F$ has a one-variable nonzero integer relation of size $g$.
Transport that relation under the coefficient-field embedding by w461332 and rename its variable to the distinguished option index, which is an injective renaming.
It is still nonzero, vanishes at the image of $c$, and preserves the size bound.
Together with $|\tau|\le g$ this proves its presentation over $y$ without any increase of the parameter.
These last two clauses are sharper than the common $T(20,g)$ estimate.
This is the six-part closure theorem used in the following arithmetic coefficient-encoding argument.
See [reading curve_valuation_ratio_cases](../Edition/P/AdditionalResults/B/BoundedAlgebraicRelationElimination.lean#L67-L88) and the [six-part statement](../Edition/P/AdditionalResults/E/EffectiveAlgebraicBoundStatements.lean#L26-L31).

### Why bounded polynomial operations have a common quantitative bound

The framework input w316072 is defined in [P.M89610 24–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L24-L32) and proved as w827828 in [P.M27210 174–196](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L174-L196).
The assembly P.M69090 35 uses this theorem, not an unproved closure assumption.
Throughout this discussion put $F=\overline{\mathbb Q}$, let $K$ be a field extension of $F$, and let $\sigma,\kappa$ be finite index sets with $|\sigma|+|\kappa|\le g$.
Write $\mathcal B_g(P)$ for the predicate v071449 on polynomials over $F$.
It requires both
$$
\deg P\le g,\qquad P_\alpha\in E_g\quad\text{for every exponent }\alpha,
$$
where $E_g$ is the finite set of exceptional algebraic numbers of parameter $g$ described above.
In particular the coefficient condition includes zero coefficients outside the support.
For an integer polynomial $H$ the separate predicate v992012, denoted $\mathcal Z_g(H)$ here, requires
$$
\deg H\le g,\qquad \sum_{\alpha\in\operatorname{supp}H}|H_\alpha|\le 2^g.
$$
These are different predicates: the first concerns each coefficient's algebraic relation, the second concerns a sum of absolute values of integers.
Write $T(j,g)$ for the tower w456828.T, with $T(0,g)=g+65536$.
The tower composition estimate used in v594492 is
$$
T(j,T(k,g))\le T(n,g)\qquad(j+k+1\le n).
$$
Each bound $a\le T(j,g)$ with $j\le99$ implies $a\le U(1,g)$ by w753228.
The proof uses these intermediate bounds to obtain one common parameter $U(1,g)$ in the statement.

#### Integer encodings and finite supports

The basic integer operations in [P.M27210 21–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L21-L34) are projections of the earlier integer-polynomial calculus w283160.
For $\mathcal Z_g(H)$ and a substitution $f$ with $\mathcal Z_{g'}(f_i)$ for all $i$, w156576 gives
$$
\mathcal Z_{g+gg'}(H(f)).
$$
The coefficient sum of a product is at most the product of the sums of the factors.
The total degree under the substitution is bounded by $gg'$.
These estimates explain why the parameter controls both the new degree and the coefficient sum.
For a finite tuple of integer polynomials $f_i$ satisfying $\mathcal Z_g$, w386072 gives
$$
\mathcal Z_{g+|\kappa|}\left(\sum_i f_i\right),
\qquad
\mathcal Z_{|\kappa|g}\left(\prod_i f_i\right).
$$
The empty sum and empty product are included.
The sum uses the size of the index set in the exponent bound, not the number of distinct monomials.
The product adds the degree and logarithmic coefficient-sum budgets.
When the variables split into $\sigma\sqcup\kappa$, the algebra equivalence regards an integer polynomial $R$ as a polynomial in the first block with coefficients in $\mathbb Z[X_\kappa]$.
The coefficient polynomial at an exponent $\alpha$ in the first block satisfies $\mathcal Z_g$ whenever $R$ does, by w220025.
The degree of that coefficient polynomial and its coefficient sum are bounded by those of $R$.
Finally w375114 gives $\mathcal Z_g(-H)$ and $\mathcal Z_{2g}(\partial_iH)$.
The sign does not change any absolute coefficient value.
The derivative introduces a nonnegative exponent factor bounded by $g$.

The finite-support estimate used by the encoding is proved in [P.M52341 12–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M52341.lean#L12-L25).
In v928440, if $\deg Q\le g$, every exponent in the support is at most $g$ in each coordinate.
The map from finitely supported exponent functions to their underlying functions is injective.
Thus the support injects into the product of $|\sigma|$ copies of $\{0,\ldots,g\}$, giving
$$
|\operatorname{supp}Q|\le(g+1)^{|\sigma|}.
$$
The box can contain exponents whose total degree exceeds $g$. The argument uses only that the support lies in this box.
In w221899 the monomial with exponent $\alpha$ and coefficient one is renamed and multiplied by one more variable.
If $\sum_i\alpha_i\le g$, this polynomial has integer size at most $g+1$.
The finite sum lemma w228578 combines a family of such polynomials of size $e$ over a finite set $S$ to give size $e+|S|$.
Its induction adds a new summand after enlarging its size bound to the induction parameter for the sum already constructed.
See [reading support and sum lemmas](../Edition/P/AdditionalResults/M/MultivariatePolynomialSizeEstimates.lean#L17-L30).

The encoding in [P.M27210 39–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L39-L60) first notes that membership in $E_g$ implies $1\le g$.
Indeed the nonzero integer polynomial with the given algebraic root has positive degree, and its degree is at most $g$.
Taking the coefficient at the zero exponent shows that $\mathcal B_g(Q)$ implies $1\le g$ even for the zero polynomial.
The source chooses one finite set $E_g$ from the exceptional-number enumeration theorem, with
$$
|E_g|\le T(10,g).
$$
The bound for the augmented variable set is
$$
|\sigma\sqcup E_g|=|\sigma|+|E_g|\le T(11,g).
$$
The additional variables are indexed by the elements of this fixed finite set, not by a new independent choice of coefficient field for each polynomial.
For $Q=\sum_\alpha Q_\alpha X^\alpha$ define an integer polynomial
$$
\widetilde Q(X,Y)=\sum_{\alpha\in\operatorname{supp}Q}X^\alpha Y_{Q_\alpha}.
$$
Here the variable $Y_{Q_\alpha}$ exists by the coefficient predicate.
It is a variable, not an integer encoding of the numerical value of the algebraic coefficient.
Each summand has size at most $g+1$ by w221899.
Consequently the integer size of $\widetilde Q$ is at most $g+1+(g+1)^{|\sigma|}$ by the finite sum and support bounds.
The tower calculation in w505685 enlarges this to $T(4,g)$ using $|\sigma|\le g$.
For every commutative $F$-algebra $B$ and tuple $\xi\in B^\sigma$ the evaluation identity is
$$
\widetilde Q(\xi,(\iota_B(c))_{c\in E_g})=Q(\xi).
$$
It follows by expanding the finite sum and evaluating each monomial and coefficient variable.
The quantifier over $B$ matters: one can take $B=F[X_\kappa]$ to make this identity into a polynomial substitution identity.
There is no restriction that $\xi$ consist of algebraic numbers in this identity.
See [reading integer encoding](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L45-L66).

#### Substitution over the algebraic numbers

The auxiliary evaluation theorem w466898 in [P.M27210 61–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L61-L64) takes an integer polynomial $H$ of size $g$ and at most $g$ algebraic arguments $c_i\in E_g$.
It obtains
$$
H(c)\in E_{T(20,g)}.
$$
The proof invokes the earlier arithmetic bound v784864 with the empty independent tuple, whose independence is automatic.
It uses $H/1$ as a rational expression, with denominator evaluation one.
Thus it proves bounded algebraic size, not merely algebraicity of the evaluation.

For w729032 in [P.M27210 65–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L65-L73), take an integer polynomial $H$ of size $g$ and a polynomial family $f_i\in F[X_\kappa]$ satisfying $\mathcal B_g(f_i)$.
The degree estimate for $H(f)$ follows from $\deg H\le g$ and $\deg f_i\le g$.
It is the coefficients that need additional arithmetic control.
For every $i$ choose the integer encoding $F_i(X,Y)$ of $f_i$ from w505685, of size at most $T(4,g)$.
Use the same variables $Y_c$ for all the encoded polynomials.
First form the integer polynomial $R(X,Y)=H(F_i(X,Y):i)$.
The integer substitution estimate gives size at most
$$
g+gT(4,g)\le T(6,g).
$$
The proof enlarges this to $T(10,g)$ so that the number of coefficient variables and their exceptional-number parameter are controlled by the same argument.
Regard $R$ as a polynomial in $X$ with integer polynomial coefficients in $Y$.
For each exponent $\alpha$, its coefficient $R_\alpha(Y)$ still has integer size at most $T(10,g)$.
The coefficient identity used in line 71 gives
$$
[ X^\alpha ]H(f)=R_\alpha((c)_{c\in E_g}).
$$
There are at most $T(10,g)$ entries of $E_g$, and each belongs to $E_{T(10,g)}$ by monotonicity.
The preceding evaluation theorem bounds the coefficient by the exceptional-number parameter
$$
T(20,T(10,g))\le T(31,g).
$$
Together with the degree estimate this gives $\mathcal B_{T(31,g)}(H(f))$.
The size of the original integer-polynomial variable set need not be bounded in this lemma; the target polynomial variable set and the finite set of coefficient variables are what the proof controls.

For two polynomials over $F$ the source uses one more encoding step, in v774573 at [P.M27210 74–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L74-L82).
Assume $|\sigma|,|\kappa|\le g$, $\mathcal B_g(P)$ and $\mathcal B_g(f_i)$.
Encode $P$ as an integer polynomial $\widetilde P$ of size $T(4,g)$.
In its first block substitute the given $f_i$.
In its second block substitute the constant polynomials $C(c)$ for $c\in E_g$.
Every such constant polynomial satisfies the algebraic coefficient predicate at the enlarged parameter, since $g\ge1$ and zero has that size bound.
Applying w729032 at $T(4,g)$ gives
$$
\mathcal B_{T(31,T(4,g))}(P(f)).
$$
The tower composition inequality then yields
$$
\mathcal B_{T(36,g)}(P(f)).
$$
This uses the algebraic evaluation identity of the encoding rather than assuming an integer coefficient bound for $P$.

In w880105 the endomorphism $f$ has the same variable set as $P$.
Write $A_0(x)=T(99,x)$ for w930540.A at level zero (P.M48547 12–14).
Here $U(1,g)$ is w930540.A at level three applied to $g$.
The local definition w756626.A shifts levels by five (P.M90883 7–8).
The lemma bounds every iterate of its substitution endomorphism by
$$
\mathcal B_{A_0^{[b]}(g)}((\operatorname{bind}_1 f)^{[b]}P).
$$
The zero-iterate case is the hypothesis.
For the successor step the preceding parameter is at least $g$, so both $f$ and the variable count satisfy the input bounds for v774573 at that parameter.
Its tower bound $T(36,-)$ is at most one application of $A_0$.
This proves the induction for all $b$.
Only at the final assembly does the extra restriction $b\le g$ give the common bound $U(1,g)$.
See [reading substitution and iteration](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L67-L96).

#### Partial derivatives, integer coefficients and finiteness

For w983510 in [P.M27210 91–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L91-L98), the coefficient of a partial derivative is either zero or a product $n P_{\alpha'}$ with $n\le\deg P\le g$.
The zero branch uses the positive tower parameter to bound the algebraic number zero.
In the other branch represent multiplication by $n$ as the integer polynomial $nX$ in one variable.
Its integer size is at most $T(0,g)$: the degree is one and $n\le g$ gives the coefficient bound.
The single argument $P_{\alpha'}$ is exceptional at size $g$, hence also at $T(0,g)$.
Apply w466898 at this enlarged size.
The result has parameter
$$
T(20,T(0,g))\le T(21,g).
$$
The total degree of the derivative is bounded separately by that of the input.
This proves the polynomial derivative bound without asserting that multiplication of arbitrary exceptional algebraic numbers preserves the original parameter.

In w846476, [P.M27210 99–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L99-L101), start with an integer polynomial $H$ of integer size $g$.
Each coefficient $h_\alpha$ has $|h_\alpha|\le2^g$.
Its image in $F$ is a root of the nonzero integer polynomial $X-h_\alpha$.
That polynomial has degree one and coefficient sum at most $1+2^g\le 2^{g+2}$.
Thus every coefficient is exceptional at size $g+2$.
Mapping coefficients does not increase the degree, and the conclusion is $\mathcal B_{g+2}(\iota_*H)$.
In this clause the small bound $g+2$ is retained instead of enlarging it to $U(1,g)$.

For the count w066285 in [P.M27210 102–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L102-L107), the encoding gives a surjection onto the bounded polynomials from a suitable subset of the integer polynomials of size $T(4,g)$ on $\sigma\sqcup E_g$.
More precisely the whole bounded-polynomial set is contained in the image of that finite integer-polynomial set under evaluation of the coefficient variables.
One uses the extended-cardinality bound for an image; the encoding need not be unique.
The integer-polynomial count w074208 is applied at the augmented variable count.
The parameter sum is bounded by $T(12,g)$, since both $T(4,g)$ and the variable count at most $T(11,g)$ are bounded at level eleven before addition.
Its tower estimate therefore gives
$$
\operatorname{encard}\{P:\mathcal B_g(P)\}\le T(21,g),
$$
using the composition of $T(8,-)$ with $T(12,g)$.
Every ideal generated by its size-$g$ elements is determined by a subset of this finite polynomial set.
The counting lemma used at the final assembly bounds the number of such ideals by the number of subsets, not by the number of individual polynomials.
The bound $2^{T(21,g)}$ is at most $T(23,g)$ in that assembly.
Both finite counts fit within $U(1,g)$.
See [reading derivative, integer map and count](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L97-L113).

#### Bounded algebraic presentations over independent coordinates

For a finite algebraically independent tuple $y$ over $F$, the predicate w117227 on an element $a$ means that the length of $y$ is at most $g$ and there is a nonzero integer relation of size $g$ on $(a,y)$.
The tuple $y$ itself has no nonzero integer polynomial relation, by independence and injectivity of $\mathbb Z\to F$.
This is w092495 in [P.M27210 121–123](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L121-L123).
The theorem w884572 supplies the presentations of the coordinates $y_i$ when $1\le g$ and of the images of exceptional constants of size $g$.
The absence of an integer relation on $y$ is also needed to count the possible elements of bounded size.

In the direct prerequisite [P.M17483 14–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M17483.lean#L14-L42), separate the first variable of an integer relation $H(Z,Y)$.
Specializing the coefficients at $y$ gives
$$
h_y(Z)=\sum_j H_j(y)Z^j.
$$
The coefficient and degree estimate w517334 bounds the degree by $g$ and gives size-$g$ integer polynomial coefficients $H_j$ before specialization.
The evaluation identity ev gives $h_y(a)=H(a,y)$.
If $H\ne0$ and $h_y=0$, the leading coefficient of $H$ in the distinguished variable would be a nonzero size-$g$ relation on $y$.
This contradicts the hypothesis of nz.
Consequently each nonzero admissible $H$ produces at most $g$ distinct roots.
The proof takes the union of the root sets over the finite set of integer polynomials of size $g$, including the zero polynomial as an index whose Lean root finset is empty.
A witness $H\ne0$ ensures that membership in its root finset is equivalent to vanishing.
The union count in w361913 is
$$
T(8,g+|\operatorname{Option}(\kappa)|)\,g.
$$
For $|\kappa|\le g$, w481141 of P.M27210 bounds the input $g+|\kappa|+1$ by $T(2,g)$.
The tower composition and multiplication then bound the count by $T(12,g)$.
This yields the finite size set in the framework, with no requirement that $K$ be algebraically closed.
Compare [reading specialized root sets](../Edition/P/AdditionalResults/F/FiniteSpecializedAlgebraicRootSets.lean#L19-L47) and [reading count](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L142-L149).

For rational evaluation in w352420, take a tuple $w$ of at most $g$ elements with bounded presentations over $y$ and suppose
$$
q(w)\ne0,\qquad q(w)a=p(w),\qquad\mathcal B_g(p),\ \mathcal B_g(q).
$$
Encode both $p$ and $q$ as integer polynomials on $\sigma\sqcup E_g$.
The evaluation identities preserve the nonzero denominator and the equality.
The enlarged tuple consists of $w$ together with the images of the constants $E_g$.
Its cardinality is at most $T(11,g)$; the coordinates and the independent tuple have size bounds at this parameter by the earlier lemmas and monotonicity.
The integer encodings, of size at most $T(4,g)$, also fit into it.
The earlier rational-evaluation bound v784864 therefore applies at $T(11,g)$.
Its conclusion gives the presentation of $a$ at $T(20,T(11,g))$.
The source enlarges this to
$$
T(32,g).
$$
The argument is for a fraction with nonzero denominator, not a rational expression assigned a value at a pole.
See [reading subfield_param_main](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L132-L141).

#### Deriving the bounded derivative relation

Let $\delta:K\to K$ be an $F$-derivation, and suppose $a$ and every $\delta(y_i)$ have bounded presentations of size $g$ over the independent tuple $y$.
The relation for $a$ cannot simply be differentiated and divided by its derivative in the distinguished variable: that derivative might vanish.
The source first uses the auxiliary theorem w051283 in [P.M19762 8–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19762.lean#L8-L43).
For a nonzero integer relation $H$ of size $g$, use the same specialization map $\phi:H\mapsto h_y(Z)$ as above.
It commutes with the distinguished partial derivative and the ordinary derivative in $Z$.
It also preserves evaluation at $a$.
The polynomial $h_y$ is nonzero by nonexceptionality of $y$.
The $j$-fold distinguished partial derivative of $H$ has integer size at most $2^jg$ by induction using the factor-two derivative bound.
If all derivatives through order $g$ vanished at $a$, the root multiplicity of $h_y$ at $a$ would be greater than $g$.
This contradicts its degree bound $g$, since the corresponding power of $Z-a$ divides $h_y$.
Characteristic zero is used in the root-multiplicity derivative criterion.
Choose the first nonvanishing derivative, of order $j+1\le g$; it has positive order because $H(a,y)=0$.
Then $\rho=(\partial_Z)^jH$ satisfies
$$
\rho(a,y)=0,\qquad \partial_Z\rho(a,y)\ne0,\qquad
\mathcal Z_{2^g g}(\rho).
$$
The last bound follows by $j\le g$ and monotonicity of the integer size predicate.
This is the precise relation supplied to w436514, rather than a minimal polynomial introduced with no integer size bound.
See [reading nonvanishing derivative theorem](../Edition/P/AdditionalResults/N/NonvanishingPartialDerivativeRelation.lean#L13-L48).

Now apply the derivation chain rule to $\rho(a,y)=0$.
Since the coefficients are integers, $\delta$ annihilates them.
The chain rule gives
$$
\partial_Z\rho(a,y)\delta(a)+
\sum_i\partial_{Y_i}\rho(a,y)\delta(y_i)=0.
$$
By the nonzero denominator just established,
$$
\delta(a)=\frac{-\sum_i \partial_{Y_i}\rho(a,y)\delta(y_i)}
{\partial_Z\rho(a,y)}.
$$
The integer numerator is formed in the variables of $(a,y)$ and an extra block for $(\delta(y_i))$.
The denominator is the renamed distinguished partial derivative in the same variable set.
The cardinality of this enlarged set is $1+2|\kappa|$.
The integer derivative sizes start at $2(2^g g)$.
Multiplying each derivative by one extra variable, summing over $\kappa$ and taking the negative yields the numerator.
The tower arithmetic in [P.M27210 144–162](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L144-L162) bounds both integer polynomials by $T(6,g)$.
The enlarged variable count and the size of every coordinate also fit into $T(6,g)$, using the input bound on $a,\delta(y_i)$ and the earlier presentation of $y_i$.
The rational-evaluation input v784864 with this parameter yields
$$
T(20,T(6,g))\le T(27,g)
$$
as a presentation parameter for $\delta(a)$ over $y$.
The derivative clause of the framework follows by applying this argument separately to each member of $w$.
It does not require the derivatives of $w$ to be given in advance.
See [reading size_bound_derivation](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L150-L168).

#### Converting algebraic-coefficient vanishing to an integer relation

The implication in w926371, [P.M27210 163–173](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L163-L173), starts with a nonzero polynomial $P$ over $F$ satisfying $\mathcal B_g(P)$ and $P(z)=0$.
Its conclusion is an integer relation on $z$ of size $T(33,g)$.
One cannot replace algebraic coefficients by integers while retaining the same equation.
Instead, the source embeds $F[X_\sigma]$ injectively into a field $L$ in which the images of the variables form an independent tuple $y$.
Write $\beta=P$ in the polynomial ring.
Its image $\phi(\beta)$ is nonzero.
By the earlier rational evaluation bound applied to $P/1$ at $T(0,g)$, the element $\phi(\beta)$ has a bounded integer relation with $y$.
To transfer that relation use the lemma pull in [P.M27210 108–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L108-L117).
In its general formulation, $A$ is an integral domain, $\phi:A\to L$ is injective, $\psi:A\to K$ is a ring homomorphism, and $\beta\ne0$ in $A$ satisfies $\psi(\beta)=0$.
The polynomial relation on $(\phi(\beta),\phi(t_i))$ pulls back to an identity $H(\beta,t)=0$ in $A$ by injectivity.
Separate the distinguished variable and take the first nonzero coefficient in its polynomial expansion:
$$
H(Z,T)=\sum_{j\ge j_0}H_j(T)Z^j,\qquad H_{j_0}\ne0.
$$
Since $\beta\ne0$ and $A$ is a domain, cancellation of $\beta^{j_0}$ in $H(\beta,t)=0$ gives
$$
H_{j_0}(t)\in\beta A.
$$
The source obtains this divisibility through w269268 and retains the size bound for the nonzero coefficient polynomial using w122795.
Applying $\psi$ yields $H_{j_0}(\psi(t))=0$.
Thus the specialization has a nonzero integer relation without the distinguished coordinate.
In the application $\psi$ is polynomial evaluation at $z$, and $t$ is the variable tuple $X$.
The rational-evaluation bound followed by the tower composition gives
$$
T(32,T(0,g))\le T(33,g).
$$
This is the claimed integer exceptional-tuple bound, without any assumption on the original tuple $z$ being independent.
See [reading pull](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L114-L123) and [reading exceptional_of_bounded_poly_zero](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L169-L179).

#### Assembly of the polynomial closure properties

At [P.M27210 174–196](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L174-L196) the source gathers the preceding results into w316072.
For a homogeneous component, every coefficient is either the original coefficient or zero.
Its total degree is at most the original degree, so the original parameter $g$ suffices.
The derivative and substitution bounds use $T(21,g)$ and $T(36,g)$, respectively, both within $U(1,g)$.
The iterate bound uses $b\le g$ at this final stage, as explained above.
For arbitrary variable renaming, express renaming as substitution by coordinate polynomials.
At $T(0,g)$ these polynomials meet the algebraic coefficient bound; this also covers the possibility $g=1$.
The result is bounded by $T(36,T(0,g))\le T(37,g)$.
This proof allows repeated target variables in the renaming.
For evaluation at exceptional algebraic constants, substitute constant polynomials and read the coefficient at the zero exponent of the resulting constant.
For a sum of a bounded polynomial family, use the integer sum of coordinate variables as the outer polynomial in w729032.
Its size is bounded at $T(0,g)$, yielding $T(31,T(0,g))\le T(32,g)$.
For the product, the product of the coordinate variables already has integer size at most $g$, so w729032 can be applied at $g$.
The degree and arithmetic bounds are supplied by the same substitution theorem.
The integer-to-algebraic coefficient clause retains $g+2$ as above.
The polynomial and ideal counts use $T(21,g)$ and $T(23,g)$.
The integer relation for a vanishing tuple uses $T(33,g)$.
Finally the bounded presentation count, rational evaluation and derivation use $T(12,g)$, $T(32,g)$ and $T(27,g)$.
All of these tower indices are at most $99$, which permits the same common bound $U(1,g)$.
This proves the framework statement with all of its conjunctions, under the common cardinality hypothesis $|\sigma|+|\kappa|\le g$.
See [reading polynomial_closure_properties2](../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L180-L202) and [reading framework specification](../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L30-L38).
The later ideal and fibre arguments can consequently use closure under these operations without introducing new arithmetic hypotheses.

### Extending bounded polynomial tests and choosing bounded points in fibres

The arithmetic framework uses agreement on bounded polynomial equations rather than equality of full evaluation kernels.
Its extension theorem w126738, specified in [P.M89610 36–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L36-L39), is proved by w444515 in P.M41905.
Write $F=\overline{\mathbb Q}$ and let $K/F$ be a field extension.
For a polynomial $P$ over $F$, use $\mathcal B_g(P)$ for the degree and exceptional-coefficient predicate v071449.
The equivalence of tuples $z,z'$ at size $g$, denoted here by $z\sim_g z'$, means
$$
P(z)=0\ \Longleftrightarrow\ P(z')=0
\quad\text{for every }P\text{ satisfying }\mathcal B_g(P).
$$
The tuples can lie in different extensions of $F$.
The equivalence is preserved by field embeddings, is symmetric and transitive, and can be weakened by reducing $g$.
A subset of a tuple space is invariant at size $g$ if membership passes from any member to every size-$g$ equivalent tuple in that space.
This is the predicate w673381.
The separate valuation equivalence w734571 compares the order of the values of every pair of bounded polynomials, not just their vanishing.
The conclusion of w126738 concerns finite index sets $\sigma,\kappa$ with $|\sigma|+|\kappa|\le g$.
The target field in the extension conclusion is algebraically closed, while the source field need not be.
See [reading framework statements](../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L26-L43).

#### Passing between the two arithmetic size predicates

The imported comparison framework has its own coefficient predicate, w399838.w123946.
A coefficient $c$ satisfies this predicate at $R$ when a nonzero polynomial $p\in\mathbb Z[X]$ satisfies
$$
p(c)=0,\qquad \deg p\le R,\qquad |p_j|\le R\quad\text{for all }j.
$$
The exceptional-number predicate w536022 instead requires a degree bound $g$ and a sum of absolute values of coefficients bounded by $2^g$.
These are not identical size conventions.
The first pair of lemmas in [P.M42425 11–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42425.lean#L11-L22) compares them in both directions.
For w637391, a polynomial witnessing the imported predicate at $g$ has at most $g+1$ coefficients, so its coefficient sum is at most $g(g+1)$.
The source uses the conversion theorem w324344 to put the resulting algebraic number in the exceptional set at $g+2$.
For w661304, start with the witnessing polynomial of an exceptional algebraic number at $g$.
Each coefficient in the support is bounded by the sum of absolute values of coefficients.
A coefficient outside the support is zero.
The estimate $2^g\le U(1,g)$ and $g\le U(1,g)$ therefore give the imported predicate at $U(1,g)$.
It is the very same integer polynomial that witnesses this implication.

The comparison of the polynomial predicates also needs descent of coefficients.
In [P.M41350 28–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41350.lean#L28-L42), evaluation of an integer polynomial commutes with a field embedding, so the imported coefficient predicate holds for a scalar exactly when it holds for its image.
Mapping coefficients preserves the support and total degree, since the field embedding is injective.
If $k$ is algebraically closed of characteristic zero, an element of an extension $K$ satisfying the imported predicate is in the image of $k$.
Indeed the nonzero witnessing polynomial over the integers remains nonzero over $k$ by characteristic zero.
It splits over $k$, and every root in $K$ comes from a root in $k$.
Applied coefficient by coefficient, this also shows that a polynomial satisfying the imported predicate over $K$ comes from a polynomial over $k$.
The proof uses membership in the range of coefficient mapping, not a choice of a ring homomorphism $K\to k$.

For differences of polynomials the imported bound in [P.M41350 18–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41350.lean#L18-L26) is $\operatorname{ack}(4,g+18)$.
The coefficient estimate is obtained by multiplication by $-1$ and addition in its own arithmetic calculus.
The polynomial's total degree is bounded by the maximum of the two input degrees.
The comparison w236842 in [P.M42425 23–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42425.lean#L23-L29) gives
$$
\operatorname{ack}(4,g+18)+2\le U(2,g).
$$
It uses two strict increases of the second argument, from $g+18$ to $g+19$ and then to $g+20$.
The value at $g+20$ is bounded by $\operatorname{ack}(6,U(1,g))$, which fits into $U(2,g)$.
The extra two in the inequality is needed for conversion back to the exceptional-number predicate.

The assembly w384329, [P.M42425 31–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42425.lean#L31-L54), supplies equality and valuation comparison extension in the imported framework.
For equality the comparison parameter has type Unit and the test on two values is equality.
For the valuation comparison the parameter is a proper valuation subring $O\ne\top$, and the test is $v_O(x)\le v_O(y)$.
The latter uses the valuation extension theorem with its hypotheses of properness for both subrings.
The bounded-fibre input for equality is supplied in an uncountable algebraically closed field.
Its one-variable ingredient w690790 in [P.M41350 10–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41350.lean#L10-L17) takes the complement of the finite union of roots of the nonzero polynomials in a finite test family.
All points of this complement agree on which polynomials of the family vanish: only zero polynomials do.
The complement is uncountable because the field is uncountable and the root union is finite.
It also contains a natural-number scalar among the first one more than the cardinality of the root union, since characteristic zero makes those scalars distinct.

For the conversion of set invariance, first assume a subset $S$ of $K^\sigma$ invariant under size-$g$ vanishing tests over $F$.
If two tuples agree on imported equality tests at $U(2,g)$, compare a polynomial $P$ of size $g$ over $F$ to zero.
The source enlarges the parameter to $g+1$ so that the zero polynomial also satisfies the coefficient bound.
It renames the coordinates through the finite-coordinate equivalence and maps coefficients into $K$.
The preceding comparison bounds these imported polynomials by $U(1,g+1)\le U(2,g)$.
Hence agreement on the imported tests gives agreement on the original vanishing tests and transfers membership of $S$.

Conversely assume $S$ invariant under imported equality tests at $g$.
For two imported size-$g$ polynomials $P,Q$ the equality of their values is vanishing of $P-Q$.
The difference bound and the coefficient-descent lemma lift $P-Q$ to a polynomial over $F$.
Its size in the exceptional-number convention is at most $\operatorname{ack}(4,g+18)+2$.
After renaming, it satisfies the bound $U(2,g)$.
Agreement on the original vanishing tests at this enlarged bound therefore gives agreement on every imported equality test at $g$.
This proves the other set-invariance implication.
Both comparisons retain the shift in parameter; they do not identify the two notions at the same size.
See [reading equality and valuation consequences](../Edition/P/AdditionalResults/E/EqualityAndValuationFrameworkBounds.lean#L16-L59).

#### A common field and the algebraic witnesses

The first two lemmas in [P.M41905 12–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L12-L28) construct a common field for two extensions $L,L'$ of a field $k$.
The tensor product $L\otimes_k L'$ is nontrivial by injectivity of the inclusion from $L$.
Take a maximal ideal $\mathfrak m$ of that tensor product and its quotient field.
The algebraic closure
$$
\Omega=\overline{(L\otimes_k L')/\mathfrak m}
$$
has algebra homomorphisms from both $L$ and $L'$ by composition with the tensor inclusions.
As homomorphisms of fields, they are injective.
The tensor product itself need not be a domain.
When $k=F$, apply the same construction once more, with the common field and $\mathbb C$.
The complex field has an $F$-algebra structure by algebraic closedness.
The composite embeds $\mathbb R$ as a set in the new field, so the common algebraically closed field is uncountable.
The two original embeddings are composed with its inclusion.
This construction is distinct from the common-field input w710439 that additionally realizes every prime evaluation kernel.

The eventual-boundedness facts w147368 and w351792 are in [P.M41905 30–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L30-L44).
Every $c\in F$ is algebraic over the integers, by passage from $\mathbb Q$ to its fraction-ring presentation.
Choose a nonzero integer polynomial with root $c$ and convert it to a one-variable multivariate polynomial.
Every sufficiently large $R$ bounds its degree and the sum of absolute coefficient values.
In particular that sum is at most $2^R$.
Thus $c$ is exceptional at every sufficiently large parameter.
For a polynomial over $F$, combine the degree bound, eventual boundedness of zero, and eventual boundedness of every coefficient in its finite support.
The resulting common eventual bound controls all coefficients, including those outside the support.
This assertion is eventual rather than a uniform quantitative bound for an arbitrary given polynomial.
It will be used only for a finite family of fixed coordinate equations below.

Define the bounded algebraic witness predicate w987681 in [P.M41905 46–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L46-L47).
For a parameter tuple $a$ and an element $b$, it asks for a polynomial $P(X,Z)$ over $F$ of size $g$ such that
$$
P(a,b)=0,\qquad \exists t\quad P(a,t)\ne0.
$$
The second requirement is essential: it says that the polynomial after specializing $X=a$ is not identically zero as a function of the last coordinate.
A relation that vanishes for every last coordinate would give no algebraicity of $b$ over the parameter field.

In w987681.v377363, let $j:E\to\Omega$ be an embedding of an algebraically closed extension $E/F$, and suppose the parameters are $j\circ z$ for $z\in E^\sigma$.
Map the polynomial $P$ to $E[Z]$ by evaluating the parameter variables at $z$ and keeping the last variable as the indeterminate.
Call the result $p$.
For every $t\in\Omega$, evaluation of $p$ along $j$ agrees with $P(j\circ z,t)$.
This is an equality of algebra homomorphisms proved on the two blocks of variables.
The witness $t$ makes $p$ nonzero, and the relation at $b$ makes $b$ algebraic over the embedded field $E$.
The minimal polynomial over the algebraically closed field $E$ has degree one.
Consequently there is $c\in E$ with $j(c)=b$.
No assumption that the ambient field $\Omega$ is algebraic over $E$ is used.

In the empty parameter case, w987681.small in [P.M41905 58–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L58-L69) applies the preceding descent with $E=F$.
Write $b=\iota(c)$.
Rename the single last variable of the witness polynomial to the Unit variable.
The witness of nonvanishing at another element implies this renamed polynomial is nonzero, since renaming is injective.
Its evaluation at $c$ is zero by compatibility with the embedding.
At $1\le g$ the renaming preserves the polynomial size.
The polynomial-closure theorem w316072 converts this nonzero algebraic-coefficient relation into an integer relation of size $U(1,g)$.
Thus $c$ is exceptional at $U(1,g)$.
The proof yields a quantitative bound on the descended scalar, not merely that $b$ is algebraic.
See [reading common fields, eventual bounds and witnesses](../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L18-L75).

#### Extending tests within a common field

The subtraction lemma v121055 in [P.M41905 71–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L71-L79) uses the polynomial-closure input, this time in the exceptional-coefficient convention.
Assume $|\sigma|+2\le g$ and $\mathcal B_g(P),\mathcal B_g(Q)$.
The constant polynomial $-1$ has the required coefficient bound at $g$.
Form $(-1)Q$ by the product clause for a two-entry family at $g$.
The result satisfies $\mathcal B_{U(1,g)}$.
Then form the sum $P+(-1)Q$ by the sum clause at the enlarged parameter.
The two applications of closure give $\mathcal B_{U(2,g)}(P-Q)$, using the hierarchy equality for the two successive applications.
The $+2$ in the cardinality bound counts the two indices in $\mathrm{Fin}\,2$ for each operation. The set of polynomial variables stays the same.

The next lemmas in [P.M41905 81–116](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L81-L116) transport the two comparison conventions for an algebraically closed ambient field $\Omega$.
The map up sends a polynomial of original size $g$ over $F$ to an imported-size-$U(1,g)$ polynomial over $\Omega$.
It preserves total degree and uses the coefficient conversion in w864303.
The map in v105279 works in the reverse direction.
For every coefficient of an imported-size-$g$ polynomial $P$ over $\Omega$, choose its preimage in $F$ exceptional at $g+2$ by w864303.
Reconstruct $Q$ from those chosen coefficients on the support of $P$.
The coefficient map takes $Q$ to $P$ by the support expansion formula.
Since the coefficient map is injective, equality of mapped coefficients proves that the reconstructed coefficients agree with the chosen ones even outside the support.
Total degree is preserved by the map.
The parameter $U(1,g)$ bounds $g+2$ and the original degree, so $\mathcal B_{U(1,g)}(Q)$ holds.

The evaluation identity w201548 commutes this coefficient map with evaluation in the imported finite-coordinate presentation.
For any imported comparison relation $r$ on the values of two polynomials, w607116 therefore takes imported equivalence at $U(1,g)$ and yields agreement of $r$ on every pair of original-size-$g$ polynomials.
The converse w416153 takes agreement of $r$ on every original-size-$U(1,g)$ pair and yields imported equivalence at $g$.
It uses the two coefficient descents just proved.
For the equality comparison specifically, w689211 starts with imported equivalence at $U(2,g)$.
Compare $P$ to zero after increasing its parameter to $U(1,g)$.
This gives $z\sim_g z'$.
The equivalence conclusion is only about vanishing of the original bounded polynomials.
See [reading transport of comparisons](../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L77-L122).

The tuple type in the following extension lemmas is the function space $\sigma\to\Omega$ equipped with the identity finite-coordinate chart.
For valuation comparison, w914126 in [P.M41905 123–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L123-L129) starts with proper valuation subrings $O,O'$ and agreement of all size-$U(3,g)$ original valuation comparisons for $z,z'$.
The imported extension input is applied at $U(1,g)$, which is at least $65536$ and bounds the two index-set cardinalities.
Its required stronger imported equivalence is obtained by the reverse transport w416153 and the hierarchy comparison
$$
U(1,A_{\rm imp}(1,U(1,g)))\le U(3,g),
$$
where $A_{\rm imp}$ denotes the imported hierarchy.
The additional tuple $w$ can then be extended to a tuple $w'$ on the other side.
The imported agreement on the combined tuples transports by w607116 to agreement on original size-$g$ valuation comparisons.
The valuations are not required to have a common value group; only the truth values of their order comparisons are transported.

For equality extension, w389736 in [P.M41905 130–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L130-L139) starts with $z\sim_{U(6,g)}z'$.
Apply the imported equality extension at $U(2,g)$.
The reverse comparison transport requires agreement on pairs of original polynomials at a bound at most $U(4,g)$, since
$$
U(1,A_{\rm imp}(1,U(2,g)))\le U(4,g).
$$
For two such polynomials, equality of their values is equivalent to vanishing of their difference.
The subtraction lemma bounds the difference by $U(2,U(4,g))$, which is at most $U(6,g)$.
The size assumption on $z,z'$ consequently supplies the required comparison agreement.
The imported extension returns a tuple $w'$ with equality agreement on the enlarged coordinate space at its output parameter.
Apply w689211 to get
$$
(z,w)\sim_g(z',w').
$$
This lemma is initially within one algebraically closed field, not yet the cross-field conclusion of w126738.
See [reading valuation and equality extensions](../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L129-L145).

#### Invariant fibres and finite algebraic approximations

Let $\Omega$ now be uncountable and algebraically closed. Take a size-$g$ invariant set $S$ with $|\sigma|+|\kappa|\le g$ and suppose $(a,b)\in S$.
The fibre lemma w644784 in [P.M41905 141–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L141-L153) applies the imported bounded-fibre input at $U(2,g)$.
The same fixed parameter $a$ is used throughout the fibre.
Agreement of imported equality tests at the chosen parameter yields original vanishing agreement by w689211.
Therefore the original invariance assumption supplies the imported invariance hypothesis.
The first conclusion is a tuple $b'$ in the fibre with an imported bounded-algebraicity witness for each coordinate $b'_j$.
If the fibre is countable, each coordinate of the given $b$ has such a witness, and the theorem bounds the natural-number cardinality of the fibre.
In particular the second conclusion is not asserted for an arbitrary infinite uncountable fibre.

For each witness polynomial over $\Omega$ the reverse coefficient transport v105279 produces a polynomial over $F$.
The two evaluation conditions are preserved by mapping coefficients, so the relation and the nonzero test at another last coordinate survive.
The quantitative comparison bounds the resulting witness predicate w987681 at $U(5,g)$.
The imported count bound $A_{\rm imp}(2,U(2,g))$ is at most $U(4,g)$.
Hence
$$
\begin{gathered}
\exists b'\colon (a,b')\in S,\quad
\forall j\ w987681(U(5,g),a,b'_j),\\
S_a\text{ countable}\ \Longrightarrow\
\left(\forall j\ w987681(U(5,g),a,b_j)\right)
\ \land\ \operatorname{Set.ncard}(S_a)\le U(4,g).
\end{gathered}
$$
Here $S_a=\{v:(a,v)\in S\}$.
Finiteness matters because `Set.ncard` returns zero on infinite sets.
In [P.M72662 63–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72662.lean#L63-L68) the proof embeds this countable fibre into tuples of roots drawn from a finite set.
The product estimate in [P.M92392 7–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M92392.lean#L7-L12) proves finiteness and bounds the cardinality of the whole fibre.

The auxiliary empty-block lemma w331618 in [P.M41905 155–157](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L155-L157) takes a size-$g$ invariant subset of $\Omega^\sigma$.
Its pullback to the tuple space indexed by $\varnothing\sqcup\sigma$ is invariant at $g+1$.
To transfer each bounded test, rename its variables by the second inclusion.
This inclusion is injective and preserves the coefficient bound at the enlarged positive parameter.
Evaluation after renaming agrees with evaluation on the original tuple.
The source keeps the extra one in the size.

For v749107 in [P.M41905 159–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L159-L168), take any tuple $z$ in an extension $\Omega/F$ with $|\sigma|\le g$.
Embed $\Omega$ into a common uncountable algebraically closed field $E$ by w641148.
In $E$, consider the set of tuples that are size-$g$ equivalent to $z$.
It is invariant by transitivity and contains the image of $z$.
Use the empty-block lemma and the existential part of w644784 at parameter $g+1$.
This yields a tuple $b$ of the same size-$g$ equivalence class, each of whose coordinates has a witness over the empty parameter tuple at $U(5,g+1)$.
Apply w987681.small to each coordinate.
The witnesses descend to $a_i\in F$ exceptional at
$$
U(1,U(5,g+1))\le U(7,g).
$$
The equality $b=\iota\circ a$ and preservation of equivalence under field embeddings give $z\sim_g a$.
Thus the bounded algebraic tuple need not realize the full evaluation kernel of $z$.
It realizes precisely the bounded equivalence required by the theorem.
See [reading invariant fibres and bounded points](../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L147-L174).

#### Assembly over different fields and the finite-set conclusion

The final theorem w444515, [P.M41905 170–205](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L170-L205), gathers four conclusions.
For the first, take an arbitrary source field $L/F$, an algebraically closed target field $K/F$, tuples $z,z'$ in these fields, respectively, and $w$ in the source field.
Assume $z\sim_{U(9,g)} z'$.
Embed both fields into a common uncountable algebraically closed field $\Omega$ using w641148.
Within that field apply w389736 at the weaker hypothesis $U(6,g)$.
The output is a combined tuple with the target parameter block and some additional tuple in $\Omega$ agreeing with $(z,w)$ at size $g$.
It is not yet an additional tuple in $K$.
Use the invariant set in $\Omega$ of tuples equivalent to the image of $(z,w)$.
In its fibre over the image of $z'$ the existential witness conclusion of w644784 gives another tuple with each additional coordinate bounded algebraic over that fixed parameter block.
Since $K$ is algebraically closed, the descent lemma w987681.v377363 places each of these coordinates in the image of $K$.
Choose their preimages $w'_j$ in $K$.
Compatibility with both embeddings and transitivity of bounded equivalence give $(z,w)\sim_g(z',w')$ in the original fields.

The second conclusion follows directly from v749107, enlarging the coefficient bound $U(7,g)$ to $U(9,g)$.
For the third, take a finite size-$g$ invariant subset $S$ of $F^\sigma$.
Embed $F$ in an uncountable algebraically closed field $\Omega$.
Let $S^*$ be the set of tuples in $\Omega^\sigma$ size-$g$ equivalent to at least one member of $S$.
The image of $S$ is contained in $S^*$.
For the reverse inclusion, fix $b\in S^*$.
Choose a common sufficiently large parameter $R\ge g$ bounding every polynomial
$$
X_i-c_i\qquad(c\in S,\ i\in\sigma)
$$
in the original coefficient convention.
Such a parameter exists by w351792 and finiteness of the family.
The theorem v749107 gives $a'\in F^\sigma$ with $a'\sim_R b$.
Since $b$ is equivalent at $g$ to some member of $S$ and $R\ge g$, invariance puts $a'$ in $S$.
Its own coordinate polynomials $X_i-a'_i$ thus belong to the chosen bounded family at $R$.
They vanish at $a'$, so they vanish at $b$ by the size-$R$ agreement.
Therefore $b_i=\iota(a'_i)$ for every $i$.
This proves $S^*=\iota(S)$, not just a bound on the number of representatives of equivalence classes.
The eventual parameter $R$ is eliminated from the final estimates.

Now $S^*$ is finite and hence countable, since the map from $S$ is injective.
Use w331618 and the countable-fibre part of w644784 with the empty parameter block at $g+1$.
For a nonempty $S$ choose any member to apply the countable-fibre conclusion; the empty case has cardinality zero.
The bound on the whole fibre is $U(4,g+1)$, which the source enlarges to $U(9,g)$.
By the image equality and injectivity this is also a bound on $|S|$.
For every member and each coordinate, the countable-fibre conclusion also gives an empty-parameter witness at $U(5,g+1)$.
The small-witness lemma puts its preimage in $F$ in the exceptional set at $U(1,U(5,g+1))$.
Enlarging to $U(9,g)$ proves the required coefficient bound for every member of $S$, not only some chosen representative.
Finally the fourth conclusion is w914126 with the stronger input valuation parameter $U(9,g)$ weakened to $U(3,g)$.
This completes all four clauses of w126738.
The framework assembly P.M69090 38 supplies the two previously proved inputs w864303 and w316072 to w444515.
See [reading equivalence_extension_of_closure](../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L176-L211).
The following ideal and bounded-linear-relation arguments use this extension theorem to transport vanishing conditions on finite tests across fibres.

### How the height input reaches the three conclusions

The intermediate assembly in [P.M93940 20–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L34) is a chain of applications of earlier theorems. Its single explicit height input in the final declaration is `w085426 : v805736`, the alternative of [P.M16746 26–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L26-L28) (reading name `ExceptionalOrBoundedHeight`). The table traces how this height alternative enters the final point count. It lists direct calls within P.M93940 only.

| Original declaration (line) | Reading name | Direct dependencies within P.M93940 |
| --- | --- | --- |
| `w969305` (20) | `lattice_model_of_height_bound` | height input |
| `w682375` (21) | `eventually_uniform_of_local_bounds` | none |
| `w226404` (22) | `general_type_specialization` | none |
| `w739165` (23) | `dominance_of_parameter_relations` | `w226404` |
| `w714944` (24) | `connected_projection_consequence` | none |
| `w188317` (25) | `good_reduction_bound` | none |
| `w421287` (26) | `bounded_subfield_presentation` | `w714944`, `w188317` |
| `w299770` (27) | `opposite_bracket_centralizes_negative` | none |
| `w986313` (28) | `bounded_general_type_point_tuple` | `w421287`, `w299770` |
| `w638255` (29) | `point_bound_of_lattice_model` | `w986313`, `w421287`, `w969305` applied to the height input |
| `w897703` (30) | `dominated_chart_bound` | `w682375`, `w739165`, `w638255` applied to the height input |
| `w230295` (31) | `component_and_image_bounds` | none |
| `w043545` (32) | `period_representation_of_chart_bounds` | `w897703` applied to the height input, `w230295` |
| `w615590` (33) | `point_bound_of_period_representation` | `w043545` applied to the height input, `w230295` |
| `w056387` (34) | `uniform_lang_and_count_bounds` | `w615590` applied to the height input |

A row marked “none” uses results from earlier modules. The Lean result types explain the role of each step, which can be hard to see from the names alone.

Line 28 proves `GeneralTypeSubfieldOfFiberPower` (P.M16746 54–56): a bounded array in a fibre realizes the common relations of arrays in that fibre, and its coordinates together with the parameters generate a field containing a nontrivial general-type subfield. Line 29 uses that result, the bounded presentation of line 26 and the lattice-model result of line 20 to obtain `PolynomialObstructionOnFiberPower` (P.M16746 57–59). The resulting polynomial is nonzero on one array and vanishes on all arrays satisfying the rational specialization conditions. The height input first enters this part of the proof through line 20.

Line 30 then combines the generic-point principle, dominance transfer, and the obstruction to obtain the bounded separator for equations with coefficients in the field generated by independent parameters. Line 32 applies the recursive cover theorem to that separator and the component bound. Line 33 applies the finite-extension assembly to the resulting cover and the same component-and-image bound. Its result still takes the two general-type inputs required by P.M16746 67. Line 34 supplies those inputs explicitly (original `w287517` and `v440608`; reading names `ratio_generation_certificate` and `power2`). This completes the conjunction of the three conclusions.

See the [reading assembly](../Edition/P/UniformPoints/U/UniformLangAndCountingAssembly.lean#L25-L39).

### How the height dichotomy gives a polynomial on the model

The first arrow of the assembly is [P.M09286 9–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09286.lean#L9-L26), original `v663616`, reading name `shearedGrading`. The result is the predicate `LatticeModel` ([P.M16746 29–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L29-L30)). For a bounded tuple $w:\sigma\to K$ whose generated field over $\overline{\mathbb Q}$ is of general type and not the bottom intermediate field, it provides a polynomial $P$ over $\overline{\mathbb Q}$ outside the evaluation kernel of $w$. This polynomial vanishes at every tuple $y$ with coordinates in the designated exceptional field at $g$ and with evaluation kernel containing that of $w$. The size bound controls both total degree and coefficients.

Let $C$ be the function supplied by the height dichotomy. The exact choices at lines 10–13 are

$$
h=U(40,g+g),\qquad b=C(h)+h,\qquad B(g)=U(4,b).
$$

Here $U(i,s)$ is the iterated growth function in the proof. The proof constructs the bound on $B(g)$ using [P.M69354 59–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L59-L61), namely $U(i,s)\le\operatorname{ackIterate}(7,21i,s)$, and the given bound on $C$. The indexed `Control` composition and addition rules yield the required bound $\operatorname{ackIterate}(19,100^2,g)$, without requiring monotonicity of $C$.

#### The rational field used for the height alternative

The source first constructs a field generated over the rationals,
rather than applying the height input directly to the field over
$\overline{\mathbb Q}$. In the following let $k_0=\overline{\mathbb Q}$,
and write $I_k(t)$ for the evaluation kernel of the tuple $t$
over a coefficient field $k$.

**Restricting to a generated field.**
In [P.M73880 14–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L14-L21),
`v121055` starts with an arbitrary tuple $y:\iota\to K$
in a field of characteristic zero.
Let $E$ be the subfield closure of its range in $K$, let
$j:E\to K$ be the inclusion, and let $x_i\in E$ be the same
coordinate with its membership in the subfield attached.
Then $j\circ x=y$. The source proves $\mathbb Q(x)=E$,
where the intermediate field generated by $x$ is taken inside $E$.
Indeed the image of this intermediate field under inclusion
is a subfield of $K$ containing every coordinate of $y$.
By the defining minimality of the subfield closure, it contains $E$.
For an arbitrary element of $E$, membership in that image supplies
a preimage in $\mathbb Q(x)$ with the same value in $K$;
injectivity of the inclusion identifies the preimage with the
original element. This proves the required top-field equality.
The construction introduces no algebraic closure or choice
of a new algebraically independent tuple.

**Selecting a finite transcendence basis by coordinate indices.**
In [P.M73880 22–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L22-L28),
`v469795` assumes a finite tuple $y$ generating $K/k$.
The top-field equality makes the extension algebraic over the
algebra generated by $y$. The transcendence-basis existence
theorem chooses a subset $S\subseteq\operatorname{range}y$
that is a transcendence basis.
This set is finite because the coordinate range is finite.
Choose an enumeration $\operatorname{Fin}(r)\simeq S$,
and for each enumerated element choose a coordinate index
$\phi(i)$ at which that element occurs.
The equality of the two tuples, one enumerating $S$ and
one given by $y\circ\phi$, transports the basis property.
Thus the source returns an index map
$\phi:\operatorname{Fin}(r)\to\iota$,
not only a set of elements of the ambient field.
This is needed for using the same coordinate positions in a
rational model and in its specializations.
Algebraic independence of the resulting tuple implies that
the selected indices are distinct.

The evaluation lemma `w838459` at
[P.M73880 29–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L29-L31)
works for any homomorphism $j:A\to B$ between characteristic-zero
fields. It is compatible with their rational algebra structures.
For a rational polynomial $P$ one has
$$
P(j\circ x)=j(P(x)).
$$
Because $j$ is injective, vanishing on the two tuples is equivalent.
No assertion of equality between evaluation ideals over
different coefficient fields is made.

**Constructing the model and its integer relation certificates.**
In [P.M73880 34–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L34-L61), the lemma
`w539151` starts with a bounded-defect tuple $w:\sigma\to K$
generating $K$ over $k_0$, with $K/k_0$ of general type.
Let $e:\operatorname{Fin}(|\sigma|)\simeq\sigma$.
The first construction supplies $E$, $j:E\to K$ and $x$
with $j\circ x=w\circ e$ and $\mathbb Q(x)=E$.
Apply the coordinate-basis lemma to $w\circ e$ over $k_0$;
write its basis as $w\circ e\circ T$ for
$T:\operatorname{Fin}(n)\to\operatorname{Fin}(|\sigma|)$.
The basis is independent, so $T$ is injective and $n\le|\sigma|$.

The size hypothesis on $w$ gives both $|\sigma|\le g$ and
the bounded evaluation-ideal predicate at $g$.
The coordinate-size-and-ideal input is the third implication of
`w511577` in [P.M89610 56–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L56-L57).
For the pair of index sets in the present application,
$$
|\sigma|+n\le 2g.
$$
The proof enlarges the bounded-defect budget of $w$ from $g$
to $g+g$, and supplies the independence of the selected basis,
the inclusion of its range in the full coordinate range,
and algebraicity of every $w_{e(l)}$ over the selected basis field.
The last property follows from the transcendence-basis property.
Consequently the input gives, for each $l$, a nonzero integer
polynomial $H_l$ in the option variables with the prescribed
bounded-integer-polynomial predicate at $h=U(40,g+g)$,
and the identity
$$
H_l(w_{e(l)},w\circ e\circ T)=0.
$$
The distinguished variable corresponds to the coordinate $l$;
the other variables correspond to the selected basis.
These certificates come from the bounded relation input,
not from an estimate of the coefficients of an arbitrary
minimal polynomial chosen after constructing $E$.

Pull this identity back along $j$. The integer algebra maps
are compatible with $j$, and the equality $j\circ x=w\circ e$
identifies both option tuples, including their distinguished
coordinates. Since $j$ is injective,
$$
H_l(x_l,x\circ T)=0.
$$
The polynomial itself is unchanged: its nonzero condition
and size predicate are inherited directly from the certificate.
Thus every $x_l$ has the required bounded algebraic description
relative to $x\circ T$.

**Why the same positions give a basis over the rationals.**
In $K$, the image $j\circ x\circ T$ is independent over $k_0$.
Restrict scalars from $k_0$ to $\mathbb Q$ and use the
injectivity of $j$ to get independence of $x\circ T$ over $\mathbb Q$.
To show that this independent tuple is a transcendence basis of
$E/\mathbb Q$, the source shows that every $x_l$ is algebraic
over the algebra generated by $x\circ T$.
Otherwise the option independence criterion would make
$(x_l,x\circ T)$ independent over $\mathbb Q$.
Restricting the resulting vanishing test to integer coefficients
uses the injectivity of $\mathbb Z\to\mathbb Q$.
The nonzero integer relation $H_l$ just constructed contradicts
this independence.
All $x_l$ therefore lie in the algebraic closure in $E$
of the field generated by $x\circ T$.
Since the full tuple generates $E$, the whole extension is
algebraic over that field.
This proves maximality of the independent tuple in the form
of the source's transcendence-basis criterion.

Finally, to apply general-type descent `w825979` of
[P.M32657 79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L79-L79), the source supplies
finite generation of $E/\mathbb Q$ by $x$ and the two
conditions of `v810589` in
[P.M32657 30–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L30-L31).
The image $j(E)$ contains every $w_i$ since $e$ is surjective
and $j(x_l)=w_{e(l)}$.
Therefore $k_0(j(E))=K$ by the original generation hypothesis.
Moreover
$$
\operatorname{trdeg}_{k_0}K
=n=\operatorname{trdeg}_{\mathbb Q}E,
$$
because the selected positions are transcendence bases over
the respective fields. These facts verify exactly the
generation and transcendence-degree conditions of the descent input.
The source invokes that input with general type of $K/k_0$
to conclude general type of $E/\mathbb Q$.
It does not infer general type merely from an equality of
transcendence degrees.

**Allowing an ambient field and transporting rational relations.**
The lemma `v452872` in
[P.M73880 63–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L63-L89)
does not require $w$ to generate its ambient $K$.
It instead sets $A=k_0(w)$ and regards each coordinate as an
element $u_i\in A$. Its inclusion $A\to K$ is injective.
The intermediate-field lifting identity proves $k_0(u)=A$;
compatibility of evaluation with the inclusion gives
$I_{k_0}(u)=I_{k_0}(w)$.
Thus the bounded-defect predicate for $w$ is also valid for $u$.
The previous model lemma applies to $u$, using the general-type
hypothesis on $A/k_0$ rather than on the ambient $K/k_0$.

The assumption $A\ne k_0$ ensures that the selected basis is
not empty. If $n=0$, its basis property would make $A/k_0$
algebraic. Since $k_0$ is algebraically closed, every element
of $A$ would lie in the image of $k_0$, making $A$ the bottom
intermediate field. This contradicts the hypothesis.
Accordingly the source writes the length as $n'+1$.
The new basis is independent in the ambient $K$ by injectivity
of $A\to K$.
The positive length permits use of the position $T(0)$ in
the exceptional-number branch below.

Now take $y:\sigma\to k_0$ satisfying
$I_{k_0}(w)\subseteq I_{k_0}(y)$, and a characteristic-zero
field $F$ with homomorphism $\varphi:F\to k_0$.
Assume the lifted tuple $y'$ satisfies $\varphi\circ y'=y\circ e$.
For $P\in\mathbb Q[X_{\operatorname{Fin}(|\sigma|)}]$ with
$P(x)=0$, first map its coefficients into $k_0$ and rename
the variables by $e$:
$$
Q=\operatorname{rename}_e(\operatorname{map}_{\mathbb Q\to k_0}P).
$$
The evaluation identities and $j\circ x=u\circ e$ give
$Q(u)=0$, hence $Q(w)=0$.
Kernel inclusion gives $Q(y)=0$.
Undo the renaming and coefficient mapping in this evaluation,
using $\varphi\circ y'=y\circ e$.
This yields $\varphi(P(y'))=0$, so $P(y')=0$ by injectivity.
Thus $I_{\mathbb Q}(x)\subseteq I_{\mathbb Q}(y')$.
This is precisely the relation condition for the rational height
alternative. No reverse inclusion or field homomorphism
from $E$ to $F$ is required.

#### A single polynomial for both exceptional cases

In [P.M73880 91–110](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L91-L110),
`v122109` takes an independent subtuple $w\circ f$ with
$f:\operatorname{Fin}(n+1)\to\sigma$ and $|\sigma|\le b$.
Independence implies injectivity of $f$, hence
$n+1\le|\sigma|\le b$.
The ideal $I_{k_0}(w)$ is prime, being the kernel of evaluation
into a field.
The first prime-ideal product clause of the tuple-and-ideal
closure input, [P.M89610 52–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L52-L53),
applied at $U(2,b)$ with the extra index set empty, chooses
$$
P\notin I_{k_0}(w),\qquad
\operatorname{productCoeff}_{U(2,U(2,b))}(P).
$$
Every polynomial outside that prime ideal satisfying the
size predicate at $U(2,b)$ divides $P$.
The composition bound $U(2,U(2,b))\le U(4,b)$ gives the
stated size of the chosen $P$.
In particular the choice is made before any $y$ is specified.

For a specialized tuple $y$ in either exceptional case,
the source reduces the desired vanishing to constructing a
nonzero $Q$ on the selected positions with
$$
\operatorname{productCoeff}_{U(2,b)}(Q),\qquad Q(y\circ f)=0.
$$
In the exceptional-relation case the input gives a nonzero
integer polynomial $H$ with the bounded integer predicate
at $b$ and $H(y\circ f)=0$.
The integer-to-$k_0$ coefficient map is injective, so the
mapped $Q$ remains nonzero.
The polynomial-closure clause of
[P.M89610 29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L29-L29) bounds its size by $b+2$.
The inequalities $b+65536\le U(1,b)$ and
$b+65536\le U(2,b)$ from lines 93–94 allow weakening the
size bound to $U(2,b)$.
Vanishing is preserved by coefficient mapping.

In the exceptional-number case $a=y(f(0))$ satisfies the
exceptional-number predicate at $U(1,b)$.
Use the linear polynomial
$$
Q=C(a)-X_0.
$$
The constant term and the monomial with coefficient $-1$
satisfy the size predicate at $U(1,b)$, using the constant
and monomial lemmas and the bound for the integer $-1$.
There are two summands. The variable-count condition for the
sum closure is satisfied since $n+1+2\le b+2\le U(1,b)$.
Sum closure gives size $U(1,U(1,b))\le U(2,b)$.
Evaluating at the constant tuple with value $a+1$ gives $-1$,
which proves $Q\ne0$ in the source.
At $y\circ f$ the value of $X_0$ is $a$, so the polynomial vanishes.

For either choice, $\operatorname{rename}_f Q$ is outside
$I_{k_0}(w)$: otherwise evaluation on $w\circ f$ would vanish,
and algebraic independence would imply $Q=0$.
Injective renaming preserves the size predicate at $U(2,b)$.
The common-polynomial divisibility clause now gives a
factorization $P=(\operatorname{rename}_f Q)R$.
At $y$ the first factor evaluates to $Q(y\circ f)=0$.
Thus $P(y)=0$ while $P(w)\ne0$.
The two exceptional cases use the same $P$;
the auxiliary $Q$ and the quotient $R$ may depend on $y$.

#### The exceptional field and its height normalization

In [P.M73880 112–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L112-L118),
`w086941` takes the exceptional field at $g$ itself
as the number field $F$, and its inclusion into $k_0$
as the map $\varphi$.
The number-field property and the degree and discriminant
bounds are obtained from the earlier exceptional-field result
`v952775` ([P.M09050 76–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L76-L113)).
The growth comparisons in line 115 enlarge both bounds to
$$
[F:\mathbb Q]\le U(1,g),\qquad
|\operatorname{disc}F|\le U(1,g).
$$
Every element of the exceptional field has a lift to $F$,
namely that same element regarded in the subfield.
There is no need to choose an extension containing all possible
values of a specialization separately for each tuple.

For $c\ge g$, inclusion of the exceptional fields puts
$\varphi(x)$ for $x\in F$ in the exceptional field at $c$.
The height comparison used in line 117 is
$$
h_{\mathrm{norm}}(\varphi(x))
=\frac{\operatorname{Height.logHeight}_1(x)}{[F:\mathbb Q]},
$$
where $h_{\mathrm{norm}}$ denotes original `v154339`.
The numerator is nonnegative and the finite degree is at least
one. Hence $\operatorname{Height.logHeight}_1(x)\le c$
implies $h_{\mathrm{norm}}(\varphi(x))\le c$.
The exceptional-number implication of `v952775` at $c$
and the growth monotonicity comparison give the
exceptional-number predicate at $U(1,c)$ for $\varphi(x)$.
The division by the field degree is important: the source
does not identify the two height normalizations.

Return to [P.M09286 14–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09286.lean#L14-L26).
With $h=U(40,g+g)$ and $b=C(h)+h$, the rational model
has all its algebraic descriptions at $h$.
The original count bound gives $|\sigma|\le h$, and the
degree and discriminant bounds $U(1,g)\le h$ allow the
height input at $h$ for the number field $F$.
For a tuple $y$ in the exceptional field at $g$ with kernel
containing that of $w$, lift its coordinates at the positions
$e(i)$ into $F$. The previous rational-kernel argument
establishes the required inclusion for the lifted tuple.

If the height input supplies an exceptional integer relation
on $y'\circ T$ at $C(h)$, keep the same integer polynomial and
its size certificate. Transport its vanishing through $\varphi$
using the evaluation identity (the transport lemma is
[P.M69567 19–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L19-L20)).
The coordinate identity gives the relation on $y\circ e\circ T$,
and $C(h)\le b$ enlarges the budget as needed.
If instead the height input bounds every coordinate of $y'$
by $C(h)$, apply the preceding height-normalization result
at $c=b$ to $y'(T(0))$: we have $g\le b$ and $C(h)\le b$.
Its image is $y(e(T(0)))$, giving exactly the second
exceptional case of `v122109` with $f=e\circ T$.
Both branches therefore establish vanishing of the polynomial
already chosen at $b$, with size at most $U(4,b)$ and
nonvanishing at $w$.

See the [reading rational model constructions](../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L20-L67),
[transport of relations](../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L69-L95),
[exceptional polynomial and number field](../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L97-L124),
and [height-to-lattice assembly](../Edition/P/UniformPoints/L/LatticeModelAssembly.lean#L14-L31).

### Why the admissible specializations generate the same field

The connected-family input is [P.M72054 8–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72054.lean#L8-L46) (original `w764216`, reading [connected_family_arithmetic_of_inputs](../Edition/P/UniformPoints/C/ConnectedFamilyArithmeticAssembly.lean#L13-L51)). Its target is [P.M16746 38–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L38-L41). Let $k$ be algebraically closed of characteristic zero, $L/k$ a finitely generated extension and $Z$ a nonempty irreducible closed algebraic set. Each tuple $w(q)$, indexed by $\operatorname{Option}(\sigma)$, consists of ratios of linear combinations of a fixed family $\beta_l\in L$ with coefficients taken from $q\in Z$. The distinguished coordinate of the tuple is indexed by `none`. This coordinate is distinct from the denominator common to all ratios.

The admissible parameters are those with nonzero common denominator, nonzero specialization $R_q$ of the relation polynomial, algebraically independent coordinates $w(q)\circ\operatorname{some}$, and $\deg_{\mathrm{none}}R\le d_q$, where $d_q$ is the minimal polynomial degree of $w(q)_{\mathrm{none}}$ over the field generated by the remaining coordinates. The relation is required to vanish for every point of $Z$ with nonzero denominator. If the field generated at one admissible point $p$ is of general type, the conclusion is that every other admissible point generates that same subfield of $L$.

#### The tensor-specialization lemmas used by the connected-family argument

The tensor arguments underlying the assembly in P.M72054 distinguish
three operations: evaluation of polynomial parameters, extension of the
coefficient field, and taking ratios in a field after evaluating.
The following is the chain of auxiliary proofs in P.M84306 66–189.
Keep the independent-base-extension hypothesis supplied by P.M72054 11–12;
it is not a consequence of the fact that a parameter is generic.

**Evaluation and contraction.** In [P.M84306 65–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L65-L82),
let $P$ be a commutative $k$-algebra, $F,L,L'$ fields with the scalar
tower $k\to F\to L'$, and let $e:P\to F$ and $j:L\to L'$
be $k$-algebra homomorphisms.
Write $T=P\otimes_k L$ and $E_{e,j}:T\to L'$ for the algebra map
`w456816` (reading `tensorEval2`).
The lift of the two commuting algebra homomorphisms has the rule
$$
E_{e,j}(r\otimes a)=e(r)\cdot j(a).
$$
The product here uses the image of $F$ in $L'$.
For a $k$-linear functional $\ell:L\to k$, the contraction
$C_\ell:T\to P$ is `v325187`, the composition of the tensoring of
$\ell$ on the right with the identification $P\otimes_k k\simeq P$.
Thus $C_\ell(r\otimes a)=\ell(a)r$.

Suppose that $\ell':L'\to F$ is $F$-linear and
$\ell'(j(a))=\ell(a)$, with the latter scalar mapped into $F$.
The commuting identity in `w665591` is
$$
\ell'(E_{e,j}(x))=e(C_\ell(x)).
$$
For a pure tensor this follows by pulling $e(r)$ outside $\ell'$,
using the displayed compatibility on $a$, and commuting the scalar
with $e(r)$ in $F$. The additive case follows from the linearity of
both maps; the tensor induction proves it for every $x$.

The direction of the zero test in `w666408` does not require such
extensions of the functionals. Choose a $k$-basis $(b_i)$ of $L$ and
write $x=\sum_i v_i\otimes b_i$ with finitely supported $v_i\in P$.
The coordinate functional $\ell_i$ of this basis has
$C_{\ell_i}(x)=v_i$; in the source this is the single surviving term
of the finitely supported sum.
If $e(C_\ell(x))=0$ for all $\ell$, then $e(v_i)=0$ for each index
in the support, and
$$
E_{e,j}(x)=\sum_i e(v_i)j(b_i)=0.
$$
This tests the tensor evaluation, rather than claiming that $x=0$
in the tensor product.

**Extending linear functionals.** The hypothesis `ld` of
[P.M84306 83–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L83-L91) says that every $k$-linearly
independent family in $L$ remains $F$-linearly independent after $j$.
In particular the map from the free $F$-vector space on the chosen
$k$-basis $(b_i)$ to $L'$, sending its standard vectors to $j(b_i)$,
is injective. The source chooses an $F$-linear left inverse $g$;
no finite-dimensionality of $L/k$ is required for this step.
For any $\ell:L\to k$, form the $F$-linear map
$$
\ell'=\operatorname{lincomb}_F((\ell(b_i))_i)\circ g,
$$
where each coefficient $\ell(b_i)$ is mapped into $F$.
Since $g(j(b_i))$ is the $i$-th standard vector,
$\ell'(j(b_i))=\ell(b_i)$ in $F$. Equality on the original basis
gives equality on all of $L$, proving `ext`.
This is how the proof obtains the compatible $\ell'$ used above;
it does not try to extend an arbitrary ring homomorphism.

**A matrix with a nonzero generic determinant.**
In [P.M84306 92–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L92-L107), let
$s:P\to k$ be a $k$-algebra homomorphism satisfying $e(r)=0\Rightarrow s(r)=0$ for all $r$.
For a finite family $t_b\in T$, assume that the specialized
vectors $E_{s,\mathrm{id}}(t_b)$ are linearly independent over $k$.
Here the field of parameter values at specialization is $k$,
and the target of the specialized evaluation is $L$.
A left inverse of the linear-combination map for these vectors
provides $k$-linear functionals $\lambda_a:L\to k$ such that
$$
\lambda_a(E_{s,\mathrm{id}}(t_b))=\delta_{ab}.
$$
Extend them by the preceding lemma to $\lambda'_a:L'\to F$.
The matrix used in the proof has entries in the parameter ring:
$$
M_{ab}=C_{\lambda_a}(t_b)\in P.
$$
The contraction identity for the specialized evaluation gives
$s(M_{ab})=\delta_{ab}$, so $s(M)=I$.
If $\det(e(M))=0$, the identity for mapping determinants implies
$e(\det M)=0$. The kernel implication then gives
$s(\det M)=0$, contrary to $\det(s(M))=1$.
Consequently $e(M)$ is an invertible matrix over $F$.

Given a relation $\sum_b c_b E_{e,j}(t_b)=0$ with $c_b\in F$,
apply $\lambda'_a$ for every $a$. The contraction identity yields
$$
\sum_b e(M_{ab})c_b=0.
$$
This is the matrix-vector equation used in the final Lean step;
invertibility makes all $c_b$ zero. It proves `v430934`:
independence at a single specialization lifts to the generic
evaluation under the stated kernel implication and `ld`.
The proof does not require the specialization to be injective.

**Equality of vanishing tests.** Now let $\mathcal S$ be a set
of $k$-algebra maps $s:P\to k$ and impose the stronger hypothesis
in [P.M84306 108–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L108-L113):
$$
e(r)=0\quad\Longleftrightarrow\quad
(\forall s\in\mathcal S,\ s(r)=0).
$$
The source lifts this equivalence from $P$ to $T$ in `v657442`.
For the forward implication assume $E_{e,j}(x)=0$.
Each functional $\ell$ on $L$ has an extension $\ell'$ by `ext`,
so $e(C_\ell(x))=\ell'(0)=0$.
For every $s\in\mathcal S$ the hypothesis therefore gives
$s(C_\ell(x))=0$ for every $\ell$.
Apply the zero test `w666408` with $s$ and the identity on $L$:
$E_{s,\mathrm{id}}(x)=0$.
For the reverse implication start with vanishing of all specialized
evaluations. The contraction identity, now with $\ell'=\ell$,
gives $s(C_\ell(x))=0$ for all $s\in\mathcal S$ and all $\ell$.
The reverse direction of the hypothesis gives $e(C_\ell(x))=0$,
and the zero test at $e,j$ gives $E_{e,j}(x)=0$.
In particular, fixing $s_0\in\mathcal S$ and a tensor $b$ with
$B_{s_0}=E_{s_0,\mathrm{id}}(b)\ne0$ gives
$B_\eta=E_{e,j}(b)\ne0$ by the forward implication.
The latter is `v164908`; the proof only needs one nonvanishing
specialization of the common denominator.

**Polynomial independence of ratios.**
In [P.M84306 114–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L114-L128), write
$A_i=E_{s_0,\mathrm{id}}(a_i)$ and
$A'_i=E_{e,j}(a_i)$ for $a_i\in T$.
Assume polynomial independence at $s_0$ of a finite coefficient family
$(c_n)\subset L$ relative to $(A_i/B_{s_0})_i$.
The monomial characterization from P.M84306 45–54 identifies
this condition with linear independence over $k$ of the family
indexed by $(n,\alpha)$, with $\alpha$ a finitely supported
nonnegative exponent function:
$$
c_n\prod_i(A_i/B_{s_0})^{\alpha_i}.
$$
The source checks an arbitrary finite set $D$ of these indices.
Set $d=\max(\{0\}\cup\{|\alpha|:(n,\alpha)\in D\})$. The finite supremum is zero when $D$ is empty.
For each $(n,\alpha)\in D$ take the tensor
$$
t_{n,\alpha}=
\left(\prod_i a_i^{\alpha_i}\right)b^{d-|\alpha|}
(1\otimes c_n).
$$
The exponent $d-|\alpha|$ is nonnegative by the supremum bound,
and no inverse in the parameter ring or tensor product is used.
For any field-valued evaluation $E$ of the tensor product with
$E(b)\ne0$, the common-denominator computation in lines 118–122 gives
$$
E(t_{n,\alpha})=
E(b)^d\left(\prod_i(E(a_i)/E(b))^{\alpha_i}\right)
E(1\otimes c_n).
$$
Indeed the product of the denominator powers is
$E(b)^{\sum_i\alpha_i}$, so after multiplication by $E(b)^d$
the remaining exponent is exactly $d-|\alpha|$.
At $s_0$ the scalar $E(b)^d$ is nonzero, so the hypothesis on the
monomial family makes the evaluated tensors independent.
Apply the determinant lemma using the kernel implication at $s_0$.
At the generic evaluation the same formula has scalar $B_\eta^d$
and coefficient $j(c_n)$. Independence of the multiplied family
implies independence of the unmultiplied family.
Since the finite set $D$ was arbitrary, the monomial criterion
gives `w072722`, polynomial independence over $F$ of $(j(c_n))$
relative to $(A'_i/B_\eta)_i$. This works with every finite
coefficient family, not just the family consisting of $1$.

**A relation that survives where the denominator vanishes.**
For $R\in P[X_i]$, the lemma `rel` in
[P.M84306 129–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L129-L147) assumes
$$
R_s\big((E_{s,\mathrm{id}}(a_i)/E_{s,\mathrm{id}}(b))_i\big)=0
$$
for all $s\in\mathcal S$ at which the denominator is nonzero.
Here $R_s$ maps the coefficients by $s$.
It proves the analogous relation with coefficients mapped by $e$.
To see the treatment of exceptional specializations, first follow
the induction on $R$. It constructs a natural exponent $N$ and
$x\in T$ such that, for every field-valued evaluation of the stated
form $\theta$ with $\theta(b)\ne0$,
$$
\theta(x)=R_\theta((\theta(a_i)/\theta(b))_i)\theta(b)^N.
$$
The notation $R_\theta$ here means mapping coefficients through
the parameter map into the field of parameter values, before
evaluation in the target field.
For a constant $r$, choose $N=0$ and $x=r\otimes1$.
For two polynomials with pairs $(N,x)$ and $(N',x')$, their sum
is represented by $(N+N',xb^{N'}+x'b^N)$.
For the product of a polynomial by $X_i$, replace $(N,x)$ by
$(N+1,xa_i)$; evaluation cancels the new denominator using
$\theta(b)\ne0$.
Thus the induction chooses one pair before any evaluation and does
not assume the exponent equals the total degree of $R$.

The tensor to which the vanishing equivalence is applied is
$x b$, not $x$. At any $s$ with denominator zero this tensor
evaluates to zero because of its last factor.
At every other $s$ the relation hypothesis and the induction
identity give zero for the first factor.
Hence $E_{e,j}(xb)=0$.
Substituting the induction formula at the generic point gives
$$
R_e((A'_i/B_\eta)_i)\,B_\eta^{N+1}=0.
$$
Since $B_\eta\ne0$, the first factor is zero.
This is the reason the relation is transported without imposing
a nonvanishing denominator at every point of the parameter set.

**Descent of subfield membership.**
In [P.M84306 148–177](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L148-L177), let $C$ be an
intermediate field of $L/k$. The further hypothesis on $e$
is that each element of $F$ is a quotient $e(r)/e(r')$ of
images of elements of $P$.
The input is $E_{e,j}(a)/B_\eta\in F(j(C))$.
The aim of `v509008` is to show that
$E_{s_0,\mathrm{id}}(a)/B_{s_0}\in C$.
A representation of the generic ratio by a rational expression
does not by itself permit evaluation at $s_0$, because its
new denominator may vanish there.

The source uses the subring
$$
H=\bigcap_{s:P\to_k k} E_{s,\mathrm{id}}^{-1}(C)\subseteq T,
$$
with the intersection over all $k$-algebra maps, not only
$\mathcal S$. Each $r\otimes c$ for $r\in P$, $c\in C$ is in $H$,
since $s(r)c\in C$ for every such $s$.
The subfield generated by $E_{e,j}(H)$ therefore contains
the scalars from $F$: use the quotient hypothesis and the
two tensors $r\otimes1,r'\otimes1$.
It contains every $j(c)$ by using $1\otimes c$.
Consequently it contains the entire field $F(j(C))$.
As the image of $H$ is already a subring, its subfield closure
consists of quotients of its elements. This produces $u,v\in H$
such that
$$
E_{e,j}(a)/B_\eta=E_{e,j}(u)/E_{e,j}(v).
$$
Lean's field division is total, so the proof checks
$E_{e,j}(v)=0$ separately: then the generic numerator $E_{e,j}(a)$
is zero because $B_\eta\ne0$, and the tensor vanishing equivalence
gives $E_{s_0,\mathrm{id}}(a)=0$. The specialized ratio is then zero.

In the other case, cross multiplication gives
$E_{e,j}(ub-av)=0$, so for every $s\in\mathcal S$ write
$$
U_s B_s=V_s A_s
$$
where $U_s,V_s,A_s,B_s$ are the specialized evaluations of
$u,v,a,b$, respectively. By the construction of $H$,
$U_s,V_s$ belong to $C$ even at points where $V_s=0$.
Choose a $C$-linear functional $\mu:L\to C$ with
$\mu(B_{s_0})=1$, using the nonzero value of the original
denominator. Regard its composite with the inclusion $C\to L$
as a $k$-linear endomorphism $f$ of $L$.
Tensoring $f$ on the right gives a $k$-linear endomorphism
$f_T$ of $T$. For every specialization the pure-tensor rule
and linearity give
$$
E_{s,\mathrm{id}}(f_T(x))=\mu(E_{s,\mathrm{id}}(x))
$$
with the right-hand side included in $L$.
Applying $\mu$ to $U_sB_s=V_sA_s$ uses the fact that both
multipliers are in $C$, and gives
$U_s\mu(B_s)=V_s\mu(A_s)$.
Combining the two identities gives
$$
V_s\big(\mu(A_s)B_s-\mu(B_s)A_s\big)=0.
$$
In the source this is a linear combination of the two
equalities; no division by $V_s$ at a specialization is made.
The tensor $v(f_T(a)b-f_T(b)a)$ thus vanishes at all
$s\in\mathcal S$. Transfer the vanishing to $e,j$.
Here, and only here, cancel the nonzero $E_{e,j}(v)$.
The remaining tensor $f_T(a)b-f_T(b)a$ has zero generic
evaluation, and hence vanishes at $s_0$.
At $s_0$ the normalization of $\mu$ now gives
$$
\mu(A_{s_0})B_{s_0}=A_{s_0}.
$$
Dividing by the original nonzero $B_{s_0}$ proves
$A_{s_0}/B_{s_0}=\mu(A_{s_0})\in C$.
In particular the argument never required $V_{s_0}\ne0$.
This supplies the membership implication used in P.M72054 40–44.

**The generic evaluation on the polynomial parameter ring.**
Finally, [P.M84306 179–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L179-L189), `gen`,
constructs the parameter field when $P=k[X_\pi]$.
For a nonempty set $Z\subseteq k^\pi$, suppose that vanishing
of a product on $Z$ implies vanishing of one factor on $Z$.
Let $I$ be the vanishing ideal of $Z$.
Nonemptiness makes $1\notin I$, and the product test proves
that $I$ is prime. The residue field of $I$ is the fraction
field of the domain $P/I$.
Take $\eta_i$ to be the image of $X_i$ in that residue field.
The natural algebra map from $P$ is evaluation at $\eta$ by
the uniqueness of polynomial evaluation.
Its kernel is exactly $I$, hence
$$
R(\eta)=0\quad\Longleftrightarrow\quad
R(q)=0\text{ for every }q\in Z.
$$
Every element of the residue field is a quotient of two elements
of $P/I$, and both lift to polynomials in $P$ by surjectivity
of the quotient map. It follows that every element of $F$ is
a quotient of two evaluations at $\eta$.
The first property supplies the vanishing test and the second
supplies the quotient hypothesis in the preceding descent argument.
The source does not choose a point of $Z$ over $k$ that has this
generic kernel; the new tuple has its coordinates in the residue
field. In P.M72054 10–13 the irreducible-family hypotheses give
the inputs to `gen`, and the independent-base-extension input
provides the compatible $j$ and `ld`.

See the [reading tensor operations and determinant argument](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L71-L113),
[vanishing tests and ratio independence](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L114-L134),
[relation and membership descent](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L135-L183),
and [generic parameter construction](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L185-L195).

#### Applying the tensor lemmas to the family

**The generic tuple and its relations (lines 10–34).** Choose a generic parameter $\eta$ of $Z$ in its function field $F$ using the earlier generic-point lemma. An independent base extension supplies an embedding $j:L\to L'$ compatible with $F$. In the tensor product $k[X_\pi]\otimes_k L$, use the elements $a_o=\sum_l X_{i(o,l)}\otimes\beta_l$. Evaluating at $q$ with the identity on $L$ recovers the specialized linear combinations. Evaluating at $\eta$ with $j$ gives the generic ones. Form the generic ratio tuple $w'$ using the same denominator position. The tensor independence lemma transfers polynomial independence of any finite coefficient family at an admissible point to the corresponding family at the generic point. Taking the family consisting of $1$ gives algebraic independence of $w'\circ\operatorname{some}$. The nonzero relation at $p$ forces $R_\eta\ne0$, since a coefficient vanishing at the generic point vanishes on all of $Z$. Clearing denominators in the relation gives $R_\eta(w')=0$. The degree lemma in P.M84306 12–26 gives integrality of $w'_{\mathrm{none}}$ over the generic coordinate field and its minimal polynomial degree $d_\eta\le\deg_{\mathrm{none}}R$.

**Descend the generic field (lines 35–38).** The supplied general-type specialization input applies to $p$ and $\eta$. The generic relation is nonzero, the generic parameter generates $F$, and $d_\eta\le\deg_{\mathrm{none}}R\le d_p$. The resulting general-type field over $F$ is then descended by the subfield descent input. Thus there is a subfield $C\subseteq L$ over $k$ such that $F(w')=F(j(C))$ in $L'$. Both inputs are earlier results used by the assembly.

**Prove equality at each admissible point (lines 39–46).** Membership of each generic ratio in $F(j(C))$ descends to membership of each specialized ratio in $C$ by the tensor specialization lemma. Hence $k(w(q))\subseteq C$. For the opposite inclusion put $E_q=k(w(q)\circ\operatorname{some})$. If a finite family in $C$ is linearly independent over $E_q$, algebraic independence of the coordinate tuple converts this to polynomial independence of that family. The tensor lemma lifts it to polynomial independence at $\eta$, hence linear independence over $E_\eta=F(w'\circ\operatorname{some})$. The lifted family lies in $F(w')$, so its size is at most $d_\eta$, by [P.M84306 27–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L27-L34). In particular its size is at most $d_q$. The equality lemma in [P.M84306 35–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L35-L40) now bounds the rank of $C/E_q$ by $d_q=[k(w(q)):E_q]$ and turns the inclusion into equality. Applying this result to both admissible parameters gives $k(w(p))=C=k(w(q))$.

### Transferring general type back from a specialization

The input in P.M16746 (the predicate now named `GeneralTypeFromSpecialization`) is proved by [P.M31477 6–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31477.lean#L6-L15), original `w352298`. It concerns two field towers $k\subseteq F\subseteq L$ and $k\subseteq F'\subseteq L'$ in characteristic zero. The tuples $\eta,p$ generate $F,F'$ over $k$, and $w,w'$ generate $L,L'$ over their respective base fields. Write $I(\eta)$ and $I(p)$ for their polynomial evaluation kernels over $k$. The input is $I(\eta)\subseteq I(p)$, not equality.

The two field presentations use a common polynomial $R$ in the variables indexed by $\operatorname{Option}(\sigma)$, with coefficients in the parameter polynomial ring over $k$. After evaluation at $\eta$ and $p$, it vanishes at $w$ and $w'$, respectively. The coordinates with index `some` are algebraically independent over the corresponding base field. The specialized polynomial is nonzero, and its distinguished-variable degree before specialization satisfies

$$
\deg_{\mathrm{none}} R
\le
\deg\operatorname{minpoly}_{F'(w'_{\mathrm{some}})}(w'_{\mathrm{none}}).
$$

The degree condition controls the distinguished coordinate. Under these hypotheses the conclusion transfers general type of $L'/F'$ to $L/F$, in the reverse direction to specialization.

**The common polynomial step.** In P.M87110, original `w802733` (211–279) and `fin` (354–389), write $R$ as a polynomial in the distinguished variable with coefficients depending on the remaining generators and the parameters. Let $e$ be the supplied degree bound. The specialized univariate polynomial is nonzero, has the distinguished specialized coordinate as a root, and has degree at most $e$. The minimal-degree hypothesis gives the reverse inequality. Thus its degree is exactly $e$.

Under the valuation assumptions of these lemmas, all original coefficients are integral and the coefficient of degree $e$ is a unit, since its specialized evaluation is nonzero. The integral-root argument `w642268` (33–56) then puts the original distinguished coordinate in the valuation ring. If it were outside, multiplying the polynomial equation by the inverse coordinate to the power $e$ would express the unit leading coefficient as a sum of elements of valuation strictly less than one.

For another polynomial relation vanishing after specialization, evaluate its coefficients in the field generated by the specialized remaining coordinates. Divide it by the specialized defining polynomial. The remainder also vanishes at the distinguished specialized coordinate and has strictly smaller degree; if nonzero it would contradict minimality. Hence the remainder is zero. The residue-field embedding on the coefficient field transfers this divisibility identity, so the original evaluation reduces to zero. In `fin`, the Gauss valuation formula handles the independent coordinates. A selected transcendence basis of the specialized combined generators, whose nonzero polynomial evaluations have valuation one, gives the reverse implication. For the entire combined tuple $\xi=(w_{\mathrm{none}},w_{\mathrm{some}},\eta)$ and specialized tuple $\xi'$, the resulting statement is

$$
\xi_j\in O,\qquad
v_O(Q(\xi))<1\ \Longleftrightarrow\ Q(\xi')=0
$$

for every polynomial $Q$ over $k$. The valuation is multiplicative.

**Equal parameter kernels.** The assembly splits on the reverse kernel inclusion. In the equality branch, [P.M87110 422–443](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L422-L443) (original `w549969`) uses the top valuation subring of $L$, where valuation less than one is equivalent to being zero. Algebraic independence verifies the Gauss formula for this trivial valuation. The preceding polynomial step therefore identifies the kernels of the *combined* tuples. The field-lifting lemma `lift'` (10–31) embeds $L'$ into $L$, matching all its generators. It first factors the polynomial evaluation map through the generated algebra and then lifts to its fraction field. The base-change/descent lemma `w839274` (58–88) applies with target base $F$. The images of the specialized parameters lie in $F$, and the image of $L'$ together with $F$ contains the generating tuple $w$, as required. This yields general type of $L/F$.

**Strict parameter inclusion.** In [P.M87110 512–548](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L512-L548) (original `w191938`), choose indices $Y$ for a transcendence basis among the specialized parameters and set $k_2=k(\eta_j:j\in Y)$. Those original coordinates are independent too, by the forward kernel inclusion. The lemma `w150478` constructs a finitely generated $k_2$-subalgebra $A\subset F$ and a nonzero $a\in A$ whose inverse does not belong to $A$. More precisely, it extends parameter specialization to a valuation subring, chooses a finite generating set of $I(p)$, and takes $a$ to be an original evaluation of a generator with maximal valuation among those generators. The strict inclusion ensures this maximum is nonzero in the value group. It adjoins the ratios of the original evaluations of the generators to $a$, as well as the parameters and $a$ itself. The chosen valuation ring $V$ contains $k_2$ and every generator of $A$. Thus $A\subseteq V$, while $v_V(a)<1$ forces $a^{-1}\notin V$ and hence $a^{-1}\notin A$.

The valuation-extension input now supplies an adapted valuation ring containing $A$ with $v(a)<1$. Every specialized polynomial relation has original evaluation of valuation less than one, by the construction of $A$. Nonzero polynomials in the selected independent parameters have valuation one, since their values belong to the coefficient field $k_2$. Algebraicity of the specialized parameters over the selected basis supplies the reverse implication, giving the exact equivalence for parameter polynomials, not just one inclusion.

In P.M87110 445–510 (original `w277558`), extend this valuation to $L$ by the Gauss formula on the independent coordinates of $w$. The common polynomial step gives the equivalence for the combined generators. A local residue map into a field $S$ now yields a $k$-embedding $L'\to S$ matching specialized generators with residues. The adapted-basis inputs identify the remaining base coordinates and the independent fibre coordinates in the residue field. Compatibility of the residue embeddings for $F$ and $L$ makes the images of the specialized parameters algebraic over the field generated by the remaining base residues; the independent fibre residues lie in the image of $L'$. The base-change/descent lemma proves the required general type statement for this residue extension. Finally the supplied `GeneralTypeBasisSpecialization` input lifts that statement back to $L/F$.

The two branches use the same distinguished-variable degree hypothesis. Only the strict branch needs a nontrivial adapted valuation and the final lifting input. The proof supplies both from earlier theorems. Compare the [reading assembly](../Edition/P/UniformPoints/G/GeneralTypeSpecializationAssembly.lean#L11-L20) and the [reading specialization lemmas](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L427-L553).

### The arithmetic degree and height companion for specialization

The arithmetic assembly has a separate input w318483, proved by w617402 in
[P.M73804 86–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73804.lean#L86-L118).
It has two clauses: a scalar degree-and-height criterion for exceptional numbers, and a uniform field and height bound for the values of bounded algebraic presentations in the model.
The field in the second clause must contain the evaluated values of *all* elements with such presentations, not just one chosen value.
The proof combines the integer-polynomial root bounds with a local-to-global height argument.
Write $F_0=\overline{\mathbb Q}$, $h(x)=\texttt{v154339}(x)$, and retain the source's tower functions $T$ and $U$.
For an integer multivariate polynomial, the size bound at $g$ is the conjunction
$$
\deg P\le g,\qquad
\sum_{\alpha\in\operatorname{supp}P}|P_\alpha|\le 2^g.
$$
It is this bound, rather than a bound on individual algebraic coefficients, that enters the evaluation argument.
See [the reading companion statement](../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L72-L74).

#### Local polynomial estimates

The starting lemmas are in [P.M04486 8–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04486.lean#L8-L34).
For a field $K$, an absolute value $v:K\to\mathbb R$, and a finite tuple $w=(w_l)$, define
$$
W_v(w)=\prod_l\max\{v(w_l),1\}.
$$
This is w382937, and w560330 gives $W_v(w)\ge1$, including for an empty tuple.
It is a product of coordinate maxima, not the maximum of all coordinates.
For $\alpha\in\operatorname{supp}P$, each exponent $\alpha_l$ is at most $\deg P$:
the degree in the corresponding variable bounds the exponent, and the total degree bounds that degree.
Consequently
$$
v(w^\alpha)=\prod_l v(w_l)^{\alpha_l}
\le\prod_l\max\{v(w_l),1\}^{\deg P}
=W_v(w)^{\deg P}.
$$
This is v454453.
The estimate is deliberately uniform in the monomial; it does not replace the total-degree bound with an assumption of equal exponents.

For a finite sum of terms of absolute value at most $C$, w223394 bounds its absolute value by the number of terms times $C$.
The nonarchimedean variant w584844 gives the bound $C$ itself, by induction on the finite sum, assuming $C\ge0$.
For an integer $m$, w213143 rewrites the absolute value of its image in $K$ as the absolute value of a sum of $|m|$ copies of $1$, using invariance under negation.
The ordinary sum estimate gives $v(m)\le |m|$.
For nonarchimedean $v$ it gives $v(m)\le1$, whether or not $m$ vanishes in $K$.
There is no assumption of characteristic zero in this local step.

Expand evaluation of an integer polynomial over its finite support.
The ordinary estimate w501216 applies the triangle inequality to the expansion and the monomial bound to each summand:
$$
v(P(w))\le
\left(\sum_{\alpha\in\operatorname{supp}P}|P_\alpha|\right)
W_v(w)^{\deg P}.
$$
The nonarchimedean estimate w206100 applies the uniform bound on integer coefficients and the nonarchimedean sum estimate:
$$
v(P(w))\le W_v(w)^{\deg P}.
$$
In [P.M46121 13–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M46121.lean#L13-L17), the two bounds are specialized to a size-$g$ polynomial, using monotonicity of powers of $W_v(w)\ge1$:
$$
\begin{aligned}
v(P(w))&\le 2^g W_v(w)^g,\\
v(P(w))&\le W_v(w)^g\qquad(v\text{ nonarchimedean}).
\end{aligned}
$$
The absence of the factor $2^g$ in the second line is needed when taking products over all nonarchimedean places.
See [reading local polynomial estimates](../Edition/P/AdditionalResults/L/LocalToGlobalPolynomialHeightBounds.lean#L13-L39) and [reading bounded evaluation](../Edition/P/AdditionalResults/A/AbsoluteHeightArithmeticBounds.lean#L18-L22).

#### A root estimate retaining the leading coefficient

In [P.M04486 35–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04486.lean#L35-L52), v485831 is stated for a univariate polynomial $p$ over $K$, a root $a$, a bound $B$ for all coefficient absolute values, and $N\ge1$.
Write $n=\operatorname{natDegree}(p)$, with $n=0$ for the zero polynomial. The lemma also assumes that every sum indexed by $0\le i<n$ whose terms have absolute value at most $C\ge0$ has absolute value at most $NC$.
The conclusion is
$$
v(\operatorname{lc}p)\max\{v(a),1\}\le NB.
$$
The source does not assume the polynomial monic.
If $v(a)\le1$, the left side equals $v(\operatorname{lc}p)$, and the coefficient bound suffices because $B\ge0$ and $N\ge1$.
Now suppose $v(a)>1$.
The identity $p(a)=0$ gives
$$
p_n a^n=-\sum_{i<n}p_i a^i.
$$
The argument multiplies the lower-term sum by $a$.
For every $i<n$, the factor $v(a)^{i+1}$ is at most $v(a)^n$ because $v(a)\ge1$.
Each summand $p_i a^{i+1}$ therefore has absolute value at most $Bv(a)^n$.
By the assumed sum estimate,
$$
v(p_n)v(a)^{n+1}\le NBv(a)^n.
$$
Cancel the positive factor $v(a)^n$ to obtain the desired estimate.
This handles the large-root branch without dividing by the leading coefficient itself.
For ordinary absolute values w223394 allows any $N\ge\max(1,n)$.
For a nonarchimedean absolute value one takes $N=1$ using w584844.
The same polynomial and its same leading coefficient will be used at every place below.
See [reading root bound](../Edition/P/AdditionalResults/L/LocalToGlobalPolynomialHeightBounds.lean#L40-L57).

#### The local-to-global product

The field now has admissible absolute values, as in
[P.M04486 54–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04486.lean#L54-L95).
The submonoid v869863 consists of real-valued families indexed by absolute values whose multiplicative support on the nonarchimedean subfamily is finite.
The multiplicative support consists of indices where the value is not one.
It is stable under multiplication, since the multiplicative support of a product is contained in the union of those of the factors.
The map v780494 takes the product of the archimedean values, using the source's multiset of archimedean places, and the finite-support product of the nonarchimedean values.
It is a monoid homomorphism:
multiplicativity follows from the finite product formula for the archimedean multiset and the product rule for finite multiplicative supports.
The multiplicity in the archimedean multiset is retained in $\operatorname{totalWeight}(K)$.

The comparison w387185 takes two such families $f,g$ with $f(v)\ge0$.
If
$$
f(v)\le Cg(v)\quad\text{for every }v,
\qquad
f(v)\le g(v)\quad\text{for nonarchimedean }v,
$$
then
$$
\operatorname{prod}(f)\le
C^{\operatorname{totalWeight}(K)}\operatorname{prod}(g).
$$
The finite archimedean product contributes one factor of $C$ for each entry of the multiset.
The nonarchimedean product contributes no such factor.
The proof applies the product inequalities to the two families separately before multiplying them.
This is why the sharper local nonarchimedean bound is essential.

For $c\ne0$, the family $v\mapsto v(c)$ belongs to the submonoid by the finite-support property of admissible absolute values.
The family $v\mapsto\max\{v(x),1\}$ also belongs to it: for $x=0$ it is constantly one, and otherwise its nonarchimedean multiplicative support is contained in that of $v(x)$.
The product of the second family is the multiplicative affine height $\operatorname{mulHeight}_1(x)$.
The product of the first family is one by the product formula.

In v233583 let $a$ and $c\ne0$ be elements of the field and suppose for integers $e,k\ge0$ that
$$
\begin{aligned}
v(c)\max\{v(a),1\}&\le 2^k W_v(w)^e&&\text{for all }v,\\
v(c)\max\{v(a),1\}&\le W_v(w)^e&&\text{for nonarchimedean }v.
\end{aligned}
$$
Use $f(v)=v(c)\max\{v(a),1\}$ and $g(v)=W_v(w)^e$ in w387185.
The product of $f$ is $\operatorname{mulHeight}_1(a)$ by cancellation of the product of $v(c)$.
The product of $g$ is $\left(\prod_l\operatorname{mulHeight}_1(w_l)\right)^e$ by multiplicativity.
Hence
$$
\operatorname{mulHeight}_1(a)
\le 2^{k\operatorname{totalWeight}(K)}
\left(\prod_l\operatorname{mulHeight}_1(w_l)\right)^e.
$$
All multiplicative affine heights are strictly positive, so taking real logarithms is legitimate.
The source uses $\log 2\le1$ to obtain
$$
\operatorname{logHeight}_1(a)
\le k\operatorname{totalWeight}(K)
+e\sum_l\operatorname{logHeight}_1(w_l).
$$
The auxiliary $c$ disappears from the global inequality, but its nonvanishing is indispensable for the product formula.
See [reading the product of local bounds](../Edition/P/AdditionalResults/L/LocalToGlobalPolynomialHeightBounds.lean#L59-L100).

#### Normalization and the two evaluation estimates

For a number field $K$ represented as a finite-dimensional subfield of the algebraic numbers, the normalization lemma w894305 in
[P.M14619 9–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M14619.lean#L9-L11) is
$$
h(x)=\frac{\operatorname{logHeight}_1(x)}{[K:\mathbb Q]}.
$$
In w269440 of [P.M46121 20–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M46121.lean#L20-L30) the field degree is positive, and the total weight equals the degree.
Divide the preceding local-to-global inequality by that degree.
This gives $h(a)\le k+e\sum_l h(w_l)$.
The height bound for addition similarly divides the unnormalized height estimate by the degree and uses $\log 2\le1$.
The multiplication inequality w221347 and the integer-power identity w245741 use the normalization after adjoining the relevant algebraic numbers in a common number field.
They give
$$
h(a+b)\le h(a)+h(b)+1,\qquad
h(ab)\le h(a)+h(b),\qquad
h(a^m)=|m|h(a)\quad(m\in\mathbb Z).
$$
The nonnegativity clause comes from the earlier scalar height theorem.
See [reading normalization and arithmetic](../Edition/P/AdditionalResults/A/AbsoluteLogHeightBasics.lean#L14-L25).

The lift in [P.M46121 32–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M46121.lean#L32-L40) constructs one number field containing an element $a$ and every coordinate of $w$ by adjoining the tuple indexed by $\operatorname{Option}(\kappa)$.
The extra index records $a$.
Evaluation of an integer polynomial in the algebraic numbers agrees with evaluation in this field followed by its inclusion, since the two ring homomorphisms agree on integer constants and all variables.
This is v159054.
The identity permits the local estimates to be applied in a number field without changing the evaluated element.

The assembly w514559 in [P.M46121 41–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M46121.lean#L41-L73) proves the three-part height input w527224.
For ordinary bounded polynomial evaluation, lift the parameters to their common number field, using $a=0$ in the auxiliary lift.
Apply the local bounds to $b=P(w)$.
The comparison with one also satisfies the same local inequalities, since $W_v(w)\ge1$ and $2^g\ge1$.
Thus the local-to-global lemma applies with the nonzero multiplier $c=1$ and with $e=k=g$.
Normalization and the evaluation identity give
$$
h(P(w))\le g\left(\sum_l h(w_l)+1\right).
$$

The root clause instead starts with a polynomial $P(Z)$ over the multivariate integer polynomial ring whose degree in $Z$ is at most $g$ and whose coefficients have the integer size bound at $g$.
After evaluation of its coefficients at $w$, the resulting univariate polynomial is assumed nonzero and has root $a$.
Lift $a,w$ into a common number field $K$.
The specialized polynomial $p$ in $K[Z]$ is still nonzero:
if it vanished, mapping it into the algebraic numbers would contradict the nonzero specialization hypothesis.
Evaluation at the lift of $a$ is zero by injectivity of the field inclusion and the composition identity for polynomial evaluation.
The degree satisfies $\deg p\le g\le 2^g$.
The nonzero leading coefficient $c$ of $p$ is used in the local root estimate.
For every absolute value the coefficients of $p$ are bounded by $2^g W_v(w)^g$.
For the lower-term sum take $N=2^g$, which is at least the number of lower terms.
The ordinary local root estimate gives
$$
v(c)\max\{v(a),1\}\le2^{2g}W_v(w)^g.
$$
At nonarchimedean places both the coefficient estimate and lower-term sum bound have no factor of $2^g$, so
$$
v(c)\max\{v(a),1\}\le W_v(w)^g.
$$
Apply the local-to-global lemma with $e=g$ and $k=2g$.
After normalization the stronger estimate is $h(a)\le2g+g\sum_l h(w_l)$.
The nonnegativity of every coordinate height allows the source to enlarge this to the stated bound
$$
h(a)\le(2g+2)\left(\sum_l h(w_l)+1\right).
$$
The root estimate does not require the specialized polynomial to be irreducible, and its degree may drop during specialization.
Only nonvanishing of that specialization is needed.
See [reading assembly](../Edition/P/AdditionalResults/A/AbsoluteHeightArithmeticBounds.lean#L25-L78) and [reading height statement](../Edition/P/AdditionalResults/E/EffectiveAlgebraicBoundStatements.lean#L22-L25).

#### Specialized integer relations and a common field of roots

Return to [P.M73804 17–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73804.lean#L17-L33).
The lemma w446492 works over a tower of fields $k\subseteq F\subseteq L$ with $F/k$ finite-dimensional.
If $c\in L$ satisfies a nonzero polynomial $q\in F[Z]$, then
$$
\deg\min_k(c)\le [F:k]\deg q.
$$
Indeed $c$ is algebraic and hence integral over $F$.
The simple extension $F(c)$ is finite-dimensional over $F$.
The degree of the minimal polynomial of its generator over $k$ is at most $[F(c):k]$.
Injectivity of the inclusion of $F(c)$ into $L$ identifies this minimal polynomial with $\min_k(c)$.
The degree formula for the tower and the equality $[F(c):F]=\deg\min_F(c)$ give the bound, since $\min_F(c)$ divides the nonzero relation $q$.
The lemma w242273 instantiates the same result for an intermediate field of $L/k$.

For the specialized relation lemmas in [P.M73804 34–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73804.lean#L34-L61), let $w$ be a tuple of algebraic numbers and assume that it is not exceptional at $g$ in the tuple sense w536890.
In other words, there is no nonzero integer polynomial of size $g$ vanishing at $w$.
For a nonzero integer relation $H(Z,Y)$ of size $g$, regard it as a univariate polynomial in the distinguished option variable $Z$ with coefficients in the integer polynomial ring in $Y$.
The option-variable equivalence is an algebra equivalence.
Its univariate degree is the degree of $H$ in the distinguished variable, at most its total degree.
The coefficient-size lemma w122795 bounds each resulting polynomial coefficient by the same size $g$.
Thus v057790 supplies exactly the bounded univariate-polynomial predicate needed in w514559.
The leading coefficient before evaluating the parameter variables is nonzero because $H\ne0$.
If the specialization of the univariate polynomial at $w$ were zero, evaluation of this leading coefficient would vanish.
It would give a nonzero size-$g$ integer polynomial vanishing at $w$, contradicting the nonexceptionality assumption.
This is nz.
The statement asserts nonvanishing. In this proof the leading coefficient survives because the tuple is nonexceptional. Specialization at an arbitrary tuple can lower the degree.

Assume $|\tau|\le g$ for the parameter index set.
The set of all size-$g$ integer polynomials on $\operatorname{Option}(\tau)$ is finite by the previously proved integer-polynomial count.
Its cardinality is at most $T(8,g+|\tau|+1)$.
The growth comparisons of w361913 give
$$
g+|\tau|+1\le T(2,g),\qquad
T(8,g+|\tau|+1)\le T(11,g).
$$
For each of the finitely many polynomials, take the finite set of roots of its specialized univariate polynomial.
Each root set has cardinality at most $g$ by the univariate degree bound.
Here the source uses the polynomial-root multiset, and the zero polynomial has empty root multiset by convention; a nonzero relation witnessing membership is separately handled by nz.
Take the union of these root sets and filter it by the actual bounded-presentation predicate w854558.
A root of a nonzero size-$g$ relation belongs to this union by evaluation compatibility and nz.
Conversely the filter requires exactly the desired bounded-presentation predicate.
The resulting finite set $s$ satisfies
$$
a\in s\ \Longleftrightarrow\ \texttt{w854558}(g,w,a),
\qquad
|s|\le T(12,g).
$$
The count follows by multiplying the number of polynomials by the root bound $g$ and applying the indexed growth inequality.
The construction supplies a single finite set containing every admissible value, not a bound on the number of roots of just one chosen relation.

In v957260, [P.M73804 62–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73804.lean#L62-L73), suppose all $w_l$ are in a finite-dimensional intermediate field $F/\mathbb Q$.
Lift the evaluated parameters to $F$.
The specialized univariate relation over $F$ maps to the specialized polynomial over $F_0$ by composition of coefficient maps, verified on the integers and variables.
It is nonzero because its image is nonzero by nz.
Evaluation at the root is zero by the option-variable evaluation identity.
Its degree is at most $g$.
Applying w242273 yields $\deg\min_{\mathbb Q}(a)\le [F:\mathbb Q]g$ for every $a$ satisfying the bounded-presentation predicate.
See [reading degree and specialized root estimates](../Edition/P/AdditionalResults/A/AlgebraicDegreeAndHeightEstimates.lean#L22-L78).

#### The scalar criterion and the model companion

The lemma w405061 in [P.M73804 74–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73804.lean#L74-L84) assumes $F/\mathbb Q$ finite with $[F:\mathbb Q]\le T(12,g)$, $a\in F$, and $h(a)\le g$.
Normalize the height in $F$ using w894305.
Since the field degree is positive, the hypothesis is equivalent to an upper bound $g[F:\mathbb Q]$ for the unnormalized affine log height.
The integer-polynomial certificate theorem w495262.v037707 in [P.M09050 43–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L43-L44) supplies a nonzero integer polynomial vanishing at the lift of $a$ in $F$. Its degree and the absolute value of each coefficient are at most $T(19,g)$.
Evaluation commutes with inclusion in $F_0$, so that certificate is also a certificate for $a$.
By w495262.w324344 in P.M09050 line 19, this makes $a$ exceptional at $T(19,g)+2$. The final tower comparison raises the bound to $T(20,g)$.
For the first clause of w617402, take $F=\mathbb Q(a)$.
The minimal polynomial degree is its field degree, at most $g$, hence at most $T(12,g)$.
Apply w405061 and the comparison $T(20,g)\le U(1,g)$.
This proves
$$
\deg\min_{\mathbb Q}(a)\le g,\quad h(a)\le g
\quad\Longrightarrow\quad
\texttt{w536022}(U(1,g),a).
$$

For the second clause of w617402, fix the source model $M$ at size $G$ with $U(1,g)\le G$, and assume that each specialized parameter $w_t=M.\mathrm{val}(M.y_t)$ belongs to the exceptional field $F_g$.
As in [P.M48547 22–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M48547.lean#L22-L37) and [P.M89610 66–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L66-L68), the ambient field $\Omega$ is algebraically closed over $\overline{\mathbb Q}$, the index type $\tau$ is finite and $M.y$ is algebraically independent over $\overline{\mathbb Q}$.
The model chooses a specialization $M.\mathrm{val}$ compatible with its valuation and sets $M.\mathrm{ht}(u)=h(M.\mathrm{val}(u))$.
The earlier exceptional-field theorem supplies a number-field structure on $F_g$ and the degree bound $[F_g:\mathbb Q]\le T(15,g)$.
If the number of parameter indices exceeds $g$, there are no bounded presentations at size $g$ by their cardinality requirement.
In this branch the source simply takes $F_g$ as the output field, enlarges its degree bound to $U(2,g)$, and the universal assertion about presentations is vacuous.
In the remaining branch $|\tau|\le g$.
The model's genericity axiom excludes an exceptional integer relation at the model size $G$ on the specialized parameter tuple.
An exceptional relation at size $g$ would also be exceptional at $G$ by monotonicity and $g\le U(1,g)\le G$.
Hence the specialized tuple is not exceptional at $g$.
Apply w361913 to it and obtain the finite set $s$ just constructed.

For an element $a$ with a bounded algebraic presentation over $M.y$ at $g$, choose its original nonzero size-$g$ integer polynomial relation.
By the valuation theorem in [P.M91081 105–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91081.lean#L105-L130), stated as w026662 in [P.M01073 27–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M01073.lean#L27-L30), the presentation and $g\le G$ put $a$ in the admissible domain.
The model supplies admissibility of each parameter coordinate. The second clause of w026662 now gives compatibility with integer polynomial evaluation on $(a,M.y)$.
The relation vanishes before applying $M.\mathrm{val}$, and the value of zero is zero.
Therefore the very same nonzero integer polynomial gives a bounded relation on $(M.\mathrm{val}(a),w)$.
This is the key implication in P.M73804 99–106.
The proof does not treat the model evaluation as an unrestricted field homomorphism on every element of its ambient field.
In particular $M.\mathrm{val}(a)\in s$.
For every $z\in s$, v957260 over $F_g$ bounds its minimal polynomial degree by $T(15,g)g$.
Its minimal polynomial over $\mathbb Q$ is nonzero because $z$ is algebraic.
The compositum-degree lemma for the finite family $s$ gives
$$
[\mathbb Q(s):\mathbb Q]\le
(T(15,g)g)^{|s|}\le T(18,g).
$$
The last inequality uses the count $|s|\le T(12,g)$ and the indexed growth estimate in P.M73804 lines 109–110.
Take the output height-elimination field $E$ to have underlying field $\mathbb Q(s)$ with the finite-dimensional structure supplied by algebraicity.
The hierarchy comparison enlarges $T(18,g)$ to $U(2,g)$.
It contains every admissible evaluated value by the membership assertion for $s$.

For the height clause, return to the particular integer relation witnessing the specialized presentation.
The option-variable lemma v057790 supplies its bounded univariate form and nz proves nonvanishing after evaluation at the specialized parameters.
Its evaluation at $M.\mathrm{val}(a)$ is zero by the same relation.
The root-height clause of w514559 therefore bounds the model height by
$$
M.\mathrm{ht}(a)\le(2g+2)
\left(\sum_t M.\mathrm{ht}(M.y_t)+1\right).
$$
The source proves $2g+2\le T(2,g)\le U(1,g)$.
All the heights in the sum are nonnegative, so increasing the factor preserves the inequality.
This proves the companion height bound at $U(1,g)$ in the same common field of degree at most $U(2,g)$.
Both conclusions retain the initial hypotheses on the model size and exceptional-field membership of its specialized parameters.
See [reading the scalar and model companion](../Edition/P/AdditionalResults/A/AlgebraicDegreeAndHeightEstimates.lean#L79-L123).
The assembly in P.M69090 45 invokes w617402 directly; the exceptional-field and height bounds used in the preceding argument have thus been proved quantitatively rather than assumed as a new principle.

### Specialization of the coefficient field and the Gauss valuation

The strict-inclusion case uses the finitely generated $k_2$-subalgebra in [P.M87110 96–151](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L96-L151) (original `w150478`). The auxiliary field $k_2\subseteq F$ must satisfy a specific compatibility condition: for every $c\in k_2$ there must be parameter polynomials $r,s$ over $k$ with
$$
s(p)\ne0,\qquad c\,s(\eta)=r(\eta).
$$
It is not enough to assume merely that $k_2/k$ has the same transcendence degree as $F'/k$.

To obtain the condition in the application, [P.M87110 519–533](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L519-L533) chooses $k_2=k(\eta_j:j\in Y)$, where $(p_j)_{j\in Y}$ is a transcendence basis of $F'/k$. Any relation on the selected original coordinates can be renamed along $Y\hookrightarrow\pi$ to a relation on $\eta$ and then transported to $p$. Independence of the selected specialized coordinates proves independence of the selected original ones.
Express an element of $k_2$ as a quotient of polynomial evaluations in these coordinates. If its denominator evaluates to zero in $F$, Lean's division convention makes the quotient zero, and the proof replaces the numerator and denominator by $0,1$. Otherwise the denominator polynomial is nonzero. Independence of the specialized selected coordinates makes its specialized evaluation nonzero too. Rename both polynomials along $Y\hookrightarrow\pi$ to obtain the required $r,s$.

**Realize the specialization by a local map.** Since $I(\eta)\subseteq I(p)$, evaluation at the specialized parameters factors through the subring $k[\eta]\subseteq F$. The target used in lines 103–109 is the algebraic closure of $F'$; its embedding of $F'$ preserves nonvanishing. The valuation-extension input applied to the resulting homomorphism gives a valuation subring $V$ of $F$ and a map extending the prescribed evaluation on $k[\eta]$, with kernel detected by valuation strictly less than one. Thus for each parameter polynomial $P$,
$$
v_V(P(\eta))<1\quad\text{if }P(p)=0,\qquad
v_V(P(\eta))=1\quad\text{if }P(p)\ne0.
$$
The second conclusion uses both integrality of $P(\eta)$ and the nonzero image under the extending map. For $c\in k_2$, apply valuation to $c\,s(\eta)=r(\eta)$ with $s(p)\ne0$. The denominator has valuation one and $r(\eta)$ has valuation at most one, so $c\in V$. This is why the fraction condition on $k_2$ was required.

**Choose generators of the specialized kernel.** The polynomial ring in the finite parameter set is Noetherian. Choose a finite generating set $G$ of $I(p)$. If all $g(\eta)$ for $g\in G$ were zero, then the entire ideal $I(p)$ would be contained in $I(\eta)$, contrary to strict inclusion. Hence the finite family of their valuations has a nonzero maximum. Choose $g_0$ attaining it and put $a=g_0(\eta)$. Then
$$
0<v_V(a)<1,\qquad
v_V(g(\eta)/a)\le1\quad(g\in G).
$$
The $k_2$-subalgebra generated by these elements is
$$
A=k_2[\{\eta_j\}_j,a,\{g(\eta)/a:g\in G\}].
$$
All its generators and its coefficient field lie in $V$, and $a^{-1}$ does not. In particular $a^{-1}\notin A$, which supplies the hypothesis of the later adapted-valuation theorem.

The conclusion of `w150478` quantifies over *any* valuation subring $O_F$ containing $A$ with $v_{O_F}(a)<1$, not only the initial ring $V$. At such a ring every generator $g\in G$ satisfies
$$
v_{O_F}(g(\eta))=v_{O_F}(a)\,v_{O_F}(g(\eta)/a)<1.
$$
Every polynomial evaluation at $\eta$ is integral since $A$ contains the coordinates and the base field. The set of polynomials whose evaluations have valuation strictly less than one is closed under sums and multiplication by arbitrary parameter polynomials. The source applies induction on the ideal span of $G$ to conclude that every $P\in I(p)$ evaluates with valuation strictly less than one. This conclusion uses the ratios in $A$; extending an arbitrary valuation containing just the parameters and $a$ would not justify it.
See [reading `exists_specialization_subalgebra`](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L101-L156).

**The reverse implication on polynomial kernels.** The helper [P.M76575 127–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76575.lean#L127-L144), original `inj`, is used twice in P.M87110. In its general setting let $x,x'$ be the original and specialized tuples, with all entries of $x$ in a valuation ring containing $k$. Let $f$ select coordinates such that every entry of $x'$ is algebraic over the algebra $B=k[x'\circ f]$. Assume that specialized zero relations have original valuation less than one, and that every nonzero polynomial in the selected original coordinates evaluates to a unit.

Suppose $P(x')\ne0$ despite $v(P(x))<1$. Algebraicity of the specialized entries over $B$ implies algebraicity of $P(x')$ by polynomial induction. The algebraicity lemma for a nonzero element gives a nonzero $b\in B$ and $t\in B[P(x')]$ such that $P(x')t=b$. Express $b=Q(x'\circ f)$ with $Q$ a nonzero polynomial. Express $t=T(x')$ by induction on the generated algebra, using renaming for coefficients from $B$. The polynomial $PT-\operatorname{rename}_f Q$ vanishes at $x'$, so
$$
v(P(x)T(x)-Q(x\circ f))<1.
$$
Since $T(x)$ is integral, $v(P(x)T(x))<1$ too. Subtract the two terms and use the sum inequality to obtain $v(Q(x\circ f))<1$, contradicting the unit hypothesis for $Q$. This proves the reverse implication without having to assume equality of the evaluation kernels over the original field.

In P.M87110 534–548, the adapted-valuation input produces $O_F$, a basis $t$ over $k_2$ and a distinguished index $i$, with $A\subseteq O_F$ and $v(a)<1$. Nonzero evaluations on the selected original coordinates $\eta|_Y$ are nonzero elements of the field $k_2\subset O_F$. Their inverses belong to the same field and hence also to the ring, giving valuation one. Apply `inj` with $f:Y\hookrightarrow\pi$: algebraicity of $p$ over its selected basis supplies its algebraicity hypothesis, while the finitely generated $k_2$-subalgebra supplies the forward vanishing implication. This yields the exact parameter equivalence required by `w277558`.

### Constructing the adapted valuation from the noninvertible element

The valuation-existence input in the strict-specialization argument is proved in [P.M03224 1–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M03224.lean#L1-L8), original `v964276`, by forwarding its hypotheses to P.M43963. This is the construction used on the algebra $A$ of parameter evaluations and ratios in P.M87110 539, with $a^{-1}\notin A$. It is separate from the proof that an already adapted valuation is discrete.

**A center at a prime ideal.** For a ring homomorphism $\psi:B\to K$ to a field and a prime ideal $\mathfrak p$ of $B$ containing its kernel, [P.M43963 9–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L9-L16) constructs a valuation ring containing the image of $B$. The image of every element outside $\mathfrak p$ is nonzero, so $\psi$ extends to the localization $B_{\mathfrak p}$. Apply the local-ring factorization theorem to that map into $K$. It supplies a valuation ring and a local homomorphism $B_{\mathfrak p}\to O$ through which the field-valued map factors. Locality identifies the units on both sides. Since a localized element coming from $b\in B$ is a unit exactly when $b\notin\mathfrak p$, the result is
$$
\psi(b)\in O,\qquad v_O(\psi(b))=1\iff b\notin\mathfrak p.
$$
The construction does not require the original ring homomorphism to be injective.

**Choose a prime using the constant coefficient of a minimal polynomial.** In [P.M43963 18–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L18-L54), suppose $D=k[X_j:j\in\sigma]$ embeds in $K$, $a\ne0$ is integral over $D$, and $a^{-1}\notin D[a]$. Let $f$ be the minimal polynomial of $a$ over the integrally closed domain $D$. Write $f(T)=Tq(T)+c$ with $c=f(0)$ and $q=\operatorname{divX}f$. The polynomial $f$ is monic and divides every polynomial in $D[T]$ vanishing at $a$.
If $c=0$, evaluating the displayed identity would give $q(a)=0$ since $a\ne0$. The minimal-polynomial divisibility theorem and $\deg q<\deg f$ then imply $q=0$, contradicting $f\ne0$. Thus $c\ne0$. If $c$ were a unit of $D$, then
$$
a^{-1}=-c^{-1}q(a)\in D[a],
$$
also impossible. Factor this nonzero nonunit in the polynomial ring and choose an irreducible divisor $P$ of $c$. The ideal $(P)$ is prime.
Take the inverse image $\mathfrak p$ of $(P)$ under the constant-coefficient homomorphism $D[T]\to D$. For any polynomial $g$ with $g(a)=0$, minimal-polynomial divisibility gives $f\mid g$ and hence $c\mid g(0)$. Since $P\mid c$, this places $g$ in $\mathfrak p$. Thus the evaluation map $D[T]\to K$ at $a$ has kernel contained in $\mathfrak p$, which is precisely the hypothesis of the preceding center lemma.
In the resulting ring $O$, all images of $D$ are integral, and an element of $D$ maps to a unit exactly when it is not divisible by $P$. The polynomial $T$ belongs to $\mathfrak p$, so its evaluation $a$ lies in $O$ but is not a unit. Consequently $v_O(a)<1$.
There is an index $i$ with $\deg_{X_i}P>0$: otherwise $P$ would be constant, hence either zero or a unit, contrary to irreducibility. If a nonzero polynomial $Q$ does not involve $X_i$, then $P$ cannot divide it, since divisibility would imply
$$
0=\deg_{X_i}Q=\deg_{X_i}P+\deg_{X_i}(Q/P)>0.
$$
Here additivity of the degree applies to nonzero polynomial factors. Thus all nonzero polynomial evaluations involving only the other coordinates have valuation one. This is the output of `v537254`, before any replacement of the basis coordinate.

**Noether normalization and the whole finite-type algebra.** In [P.M43963 88–123](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L88-L123), original `mid`, let $B$ be a finite-type $k$-algebra faithfully embedded in $K$, with $K$ algebraic over $B$, and suppose $a$ lies in the image of $B$ but $a^{-1}$ does not. Noether normalization gives an injective integral algebra map from a polynomial ring into $B$. Its variables map to a transcendence basis of $K/k$ because the two subsequent extensions are algebraic. Its index set therefore has the cardinality of the given transcendence basis indexed by $\sigma$; the source reindexes by a bijection to get $D=k[X_j:j\in\sigma]$.
Every element of $B$ is integral over the image of $D$. In particular $a$ is integral over it, and $D[a]\subseteq B$ ensures $a^{-1}\notin D[a]$. Apply the preceding minimal-polynomial argument to obtain $O,i$. Then $B\subseteq O$ because $O$ is integrally closed in $K$ and every element of $B$ satisfies a monic polynomial with coefficients in $D\subseteq O$. This is the reason the proof controls the entire finite-type algebra, not only the polynomial subring produced by normalization.
Let $u$ be the tuple of images of the variables of $D$ and replace $u_i$ by $a$. The lemma [P.M43963 58–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L58-L86), original `v469795`, gives independence of this replacement directly. The other coordinates remain independent, and all nonzero elements of their generated $k$-algebra have valuation one, by the polynomial-variable support condition. If $a$ were algebraic over that algebra, the nonzero-element relation lemma would give $ab=c\ne0$ with $b$ integral in $O$ and $c$ in the algebra of unit evaluations. This contradicts $v(a)<1$. Independence of the replacement, together with the cardinality of the original basis, gives a transcendence basis of $K/k$. The distinguished coordinate has valuation less than one, and evaluations of polynomials avoiding that coordinate are unchanged. Hence the replacement is adapted.

**Make the intermediate extension algebraic without inverting the element.** For the original finite-type algebra $A\subseteq K$ there need not be an algebraic extension $K/A$. In [P.M43963 125–146](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L125-L146), original `v044035`, choose a transcendence basis $w$ of $K$ over $A$. It is finite because independence over $A$ implies independence over $k$ and the original transcendence basis of $K/k$ is finite. Put $B=A[w]$. This is finite type over $k$, and $K$ is algebraic over it by the choice of $w$.
If $a^{-1}\in B$, express it as $p(w)$ for a polynomial over $A$. Then evaluation of $C(a)p-1$ at $w$ is zero, where $C(a)$ denotes the constant polynomial with value $a$. Independence over $A$ gives the polynomial identity $C(a)p=1$. Apply the constant-coefficient map to obtain $a\,p(0)=1$ in $A$. This would imply $a^{-1}\in A$, a contradiction.
Consequently adjoining $w$ has not inverted $a$. Apply `mid` to $B$ to obtain the adapted valuation containing $B$ and satisfying $v(a)<1$. In particular it contains $A$. This proves the full valuation-existence input in P.M03224 without an extra algebraicity assumption on the original $A\subseteq K$. See [reading prime centers and normalization](../Edition/P/AdditionalResults/V/ValuationRingsCenteredOnNonUnits.lean#L15-L60), [reading basis replacement and assembly](../Edition/P/AdditionalResults/V/ValuationRingsCenteredOnNonUnits.lean#L64-L152), and [reading input theorem](../Edition/P/AdditionalResults/B/BetweennessFromValuationCenters.lean#L11-L13).

### Extending the parameter valuation to the full tuple

The lemma [P.M87110 189–209](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L189-L209) (original `w991125`) first handles the independent fibre coordinates $y=w\circ\mathrm{some}$. In the Gauss valuation extension the value of a polynomial in $y$ with coefficients in $F$ is the maximum of the valuations of its nonzero coefficients. For $b\in k[Y_\sigma,X_\pi]$, identify it with $B\in(k[X_\pi])[Y_\sigma]$ by the sum-variable algebra equivalence. Evaluating the parameter coefficients gives
$$
B_\eta(Y)=\sum_\alpha B_\alpha(\eta)Y^\alpha,\qquad
B_p(Y)=\sum_\alpha B_\alpha(p)Y^\alpha.
$$
The sum-variable evaluation identity identifies their evaluations at $y,y'$ with the two evaluations of $b$. Since $y'$ is independent over $F'$, the second evaluation vanishes exactly when all $B_\alpha(p)=0$.
By the Gauss formula, $v(B_\eta(y))<1$ exactly when each coefficient of $B_\eta$ has valuation less than one. In checking this for an arbitrary exponent $\alpha$, the source splits into membership and nonmembership in the support after evaluating at $\eta$. In the former case the coefficient value is bounded by the maximum, and in the latter case its value is zero. Apply the exact parameter equivalence to every coefficient polynomial. This proves
$$
v(b(y,\eta))<1\iff b(y',p)=0.
$$
The reverse implication uses finiteness of the polynomial support and the fact that the maximum of finitely many values strictly below one is still strictly below one, including the empty support.

**Rearrange the common relation without increasing its degree.** In [P.M87110 298–312](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L298-L312), `hat R` means the univariate polynomial over $k[Y_\sigma,X_\pi]$ obtained by separating `none` from the other coordinates of $R$ and flattening the two remaining polynomial index sets. The option-variable equivalence gives the degree in the separated variable, and mapping coefficients along the sum-variable equivalence does not increase it:
$$
\deg(\widehat R)\le\deg_{\mathrm{none}} R.
$$
The evaluation identities at lines 300–308 show that the new univariate polynomial vanishes at the distinguished coordinate on both sides after evaluating its coefficients at $(y,\eta)$ and $(y',p)$, respectively.
To check nonvanishing on the specialized side, first evaluate the parameter coefficients in $F'$. The polynomial is nonzero by hypothesis. Separate the distinguished variable by the option equivalence, which is injective. Evaluating its remaining coefficient polynomials at $y'$ is injective by algebraic independence. Hence the specialized univariate polynomial is nonzero; no assertion of independence of the full tuple $w'$ is used.

**The correct coefficient field for division.** In [P.M87110 323–333](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L323-L333), a polynomial $f\in L'[T]$ with coefficients in $k(y',p)$ lifts coefficientwise to the field $F'(y')$. This follows because every generator of $k(y',p)$ lies in $F'(y')$. Its lift is nonzero if $f$ is nonzero, has the same degree by injectivity of the field inclusion, and has $w'_{\mathrm{none}}$ as a root if $f$ does. Therefore the assumed bound on the minimal-polynomial degree over $F'(y')$ is a lower bound on the degree of any such nonzero $f$. This is the exact input passed to the general univariate argument at line 365, even though that argument phrases its minimality hypothesis using coefficients in $k(y',p)$.

**Why matching evaluation kernels gives the field embedding.** The precise construction is [P.M87110 10–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L10-L31), original `lift'`. Suppose $x$ generates a field $L_0$ over $k$ and $w$ is a tuple in another field $S$. Let $C=k[x]$ be the generated subalgebra. Evaluation at $x$ is a surjection from the polynomial ring onto $C$: every element of $C$ belongs to the range of this evaluation map. Assume the two evaluations have identical kernels.
The inclusion $I(x)\subseteq I(w)$ makes the evaluation at $w$ factor through $C$ by the surjective algebra-homomorphism lifting lemma. Call the resulting map $h:C\to S$. For $b\in C$ with $h(b)=0$, choose a polynomial $P$ with $P(x)=b$. The defining property of the lift gives $P(w)=0$. The reverse inclusion $I(w)\subseteq I(x)$ implies $P(x)=0$, hence $b=0$. This is the injection proof in lines 19–23.
It is injectivity, not merely the existence of the algebra map, that permits extension to the fraction field: every nonzero denominator in $C$ has nonzero image under $h$. Since $\operatorname{Frac}(C)=k(x)=L_0$, the fraction-ring lifting lemma gives a $k$-embedding of $L_0$ into $S$.
For a generator $x_j$, its image under the fraction-ring inclusion is the element represented by evaluation of the variable polynomial $X_j$ in $C$. The extension agrees with $h$ on that element and $h(X_j(x))=X_j(w)=w_j$. The final composition in line 31 identifies the top intermediate field with $L_0$ via the given generation equality. The conclusion is therefore an embedding matching each specified coordinate, not simply an isomorphism of abstract fields of equal transcendence degree.
In the common-polynomial argument this lemma is used on the tuple without the distinguished coordinate before division; in the final specialization argument it is used on the full combined tuple after both directions of the kernel comparison have been proved. The two applications have different domains and the second is not needed to justify the first. Compare [reading `lift'`](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L15-L36).

**Transport the quotient identity, not a choice of roots.** For [P.M87110 226–279](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L226-L279) put $\zeta=(y,\eta)$ and $\zeta'=(y',p)$. The leading-coefficient argument already puts $\theta=w_{\mathrm{none}}$ in $O$. Choose the residue field $S$ and local map $\varphi:O\to S$ over $k$ from the residue-field lemma. The preceding Gauss equivalence and compatibility of polynomial evaluation with $\varphi$ identify the kernel of evaluation at $\zeta'$ with the kernel at $\varphi(\zeta)$. By `lift'` there is a $k$-embedding
$$
g:k(\zeta')\longrightarrow S,\qquad g(\zeta'_i)=\varphi(\zeta_i).
$$
The coefficient polynomials can be evaluated integrally on the original tuple, giving $\psi:k[\mathbf X]\to O$. The source verifies $\varphi\circ\psi=g\circ\operatorname{ev}_{\zeta'}$, where the second evaluation is regarded as taking values in $k(\zeta')$. Thus for every polynomial $T$ in the distinguished variable with coefficients in $k[\mathbf X]$,
$$
\varphi(T(\theta,\zeta))=g(T_{\zeta'})(\varphi(\theta)).
$$
Here $g$ on the right acts on the coefficients of the univariate polynomial, not on the distinguished specialized coordinate.

Let $r',q'\in k(\zeta')[T]$ be the specialized polynomials corresponding to the common relation and an arbitrary further specialized relation. Both vanish at $\theta'$. The common relation $r'$ is nonzero and cannot be constant because it has a root. Euclidean division gives $q'=r'h+u$ with $u=0$ or $\deg u<\deg r'$. Evaluation at $\theta'$ gives $u(\theta')=0$. If $u\ne0$, the minimal-degree hypothesis forces $e\le\deg u$, while $\deg r'\le e$, impossible. Thus $q'=r'h$.
Apply the coefficient embedding $g$ to this identity and evaluate at $\varphi(\theta)$. The evaluation of $g(r')$ is zero by the common original relation and the compatibility formula. Hence the evaluation of $g(q')$ is zero. Locality of the residue map gives valuation strictly less than one for the original further relation. There is no need to define $g(\theta')$ before proving this step; doing so would presuppose the desired full-tuple kernel comparison.

**Complete the full-tuple equivalence.** In [P.M87110 374–389](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L374-L389), nonvanishing of the specialized common relation makes the full tuple $w'$ dependent over $F'$. Since its `some` coordinates are independent and the full tuple generates the extension, the distinguished coordinate is algebraic over $F'(y')$. Thus $y'$ is a transcendence basis of $L'/F'$. Combine it with the selected basis $p|_Y$ to obtain a basis of $L'/k$ contained in the combined tuple.
Every nonzero polynomial in these selected specialized coordinates is nonzero upon evaluation. Its renamed evaluation in the corresponding original coordinates is integral. If that evaluation had valuation less than one, the Gauss equivalence for $(y,\eta)$ would imply the specialized evaluation was zero, a contradiction. Hence every such original basis-polynomial evaluation has valuation one.
The reverse-implication helper `inj` now applies to the full combined tuples, taking this combined transcendence basis as the selected subtuple and the univariate argument as the forward implication. It supplies the remaining direction in `fin`. See [reading Gauss and univariate lemmas](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L194-L284) and [reading rearrangement and assembly](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L303-L394).

### The compatible residue embeddings and the final general-type transfer

The base-change helper [P.M87110 58–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L58-L88), original `w839274`, is used in both branches. It starts with a $k$-embedding $g:L'\to S$ and an independently specified field $N\subseteq S$. Assume $F'$ is generated over $k$ by $p$, and the images of both $k$ and $p$ under the given maps are algebraic over $N$. Also assume $S/N$ is finitely generated and $S$ is algebraic over $N(g(L'))$. The claim is that general type of $L'/F'$ implies general type of $S/N$.

The proof equips $S$ with its $F'$-algebra structure by composing the original inclusion $F'\to L'$ with $g$. This makes $g$ an $F'$-embedding. Inside $S$ form
$$
M=g(F')N.
$$
This is an intermediate field over the newly specified copy of $F'$, not an assertion that $F'\subseteq N$. The images of $k$ and all generators of $F'$ are algebraic over $N$, so the entire image of $F'$ belongs to the relative algebraic closure of $N$ in $S$. The field $M$ is contained in that algebraic closure as well. Hence $M/N$ is algebraic.
The extension $S/M$ is finitely generated because $S/N$ is, and it is algebraic over $M(g(L'))$ because the latter field contains $N(g(L'))$. The supplied general-type base-change result gives general type of $S/M$. For descent from $M$ to $N$ the source uses the identity embedding of $S$ and the equality
$$
\operatorname{trdeg}_N S
=\operatorname{trdeg}_N M+\operatorname{trdeg}_M S
=\operatorname{trdeg}_M S.
$$
The general-type descent theorem therefore gives general type of $S/N$. This separates the two imported results and exhibits the algebraic base extension on which their consecutive use depends.

**Equality of parameter relations.** In [P.M87110 422–443](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L422-L443), original `w549969`, the top valuation ring is used with the following explicit verification of the Gauss condition. A nonzero element and its inverse both belong to the top ring, so its valuation is one. For the zero polynomial the Gauss maximum over the empty support is zero, and the evaluation is zero. For a nonzero polynomial in the independent tuple $y$, its evaluation is nonzero; every support coefficient is also nonzero, so both sides of the Gauss formula are one. The equal parameter kernels give the parameter equivalence for this ring. Applying `fin` then gives equality of the full combined evaluation kernels.
The embedding `lift'` is applied to the full specialized generators. Generation over $k$ follows from generation of $F'$ by $p$ and of $L'$ over $F'$ by $w'$, by first including all base-field elements and then the fibre generators (P.M87110 313–320, 416–419). The resulting $g:L'\to L$ has $g(p_j)=\eta_j$ and $g(w'_o)=w_o$, with the field inclusions understood. With $N=F$, the base-change helper applies: $F(g(L'))=L$ because it contains every $w_o$, and the images of the parameters already belong to $F$. There is no nontrivial residue specialization in this branch.

**Compatibility of the two residue fields.** In the strict branch, the map of valuation rings need not be an inclusion of rings in the same field. In [P.M87110 335–349](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L335-L349), let $O_F$ be the preimage of $O$ under $F\to L$. Take local maps $\varphi_F:O_F\to S_F$ and $\varphi:O\to S$ to fields, with $\varphi_F$ surjective. A local map to a field kills exactly the nonunits: a unit cannot map to zero, and locality implies that an element whose image is a unit is a unit itself. In a valuation ring this is precisely the equivalence between zero image and valuation strictly less than one.
If $b\in\ker\varphi_F$, its valuation is strictly less than one in $O_F$. Equivalence of the restricted valuation with the original one gives the same strict inequality for its image in $O$, and thus $\varphi(b)=0$. Surjectivity and this kernel inclusion give the unique induced field homomorphism
$$
\iota:S_F\longrightarrow S,\qquad
\iota(\varphi_F(b))=\varphi(b)\quad(b\in O_F),
$$
where the embedding $O_F\to O$ is understood on the right. The map is injective because it is a unital homomorphism of fields. In the application both local maps agree with the corresponding structure maps on $k_2$, so the identity also makes $\iota$ a $k_2$-embedding. This is the residue compatibility used in lines 494–506.

**The combined adapted basis.** In [P.M87110 454–477](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L454-L477) the adapted basis $t$ of $F/k_2$ has distinguished index $i$. The Gauss extension of its valuation to $L$ along $y=w\circ\mathrm{some}$ gives a ring $O$ whose preimage in $F$ is $O_F$. Each $y_s$ has valuation one by applying the Gauss formula to the coordinate polynomial $X_s$. The polynomial $R_\eta$ is nonzero: if all its coefficients vanished, the forward parameter-kernel inclusion would make all coefficients of $R_p$ vanish. Since $R_\eta(w)=0$, the tuple $w$ is dependent over $F$. Thus $y$ is a transcendence basis of $L/F$, by the option-basis lemma P.M87110 288–294. The tower-basis theorem now makes $(t,y)$ a transcendence basis of $L/k_2$.
To prove adaptedness of $(t,y)$, take a nonzero polynomial over $k_2$ avoiding the distinguished variable of $t$. The renaming lemma [P.M76575 294–313](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76575.lean#L294-L313) rewrites it as a nonzero polynomial in $y$ and the coordinates of $t$ other than $i$. In this argument the nonzero polynomial before renaming is guaranteed by injectivity of the variable inclusions. Regard it as a polynomial in $y$ with coefficients in the polynomial ring in those remaining $t$ coordinates. All the coefficient evaluations belong to $O_F$, and at least one nonzero coefficient polynomial has valuation one by adaptedness of $t$. The unit-coefficient version of the Gauss formula (P.M87110 398–404) makes the full evaluation a unit. The distinguished coordinate still has valuation less than one because the valuation restricts to $O_F$. This proves adaptedness without applying the base adaptation theorem to an arbitrary larger basis.

**The base and generation hypotheses in the residue field.** Write $\bar t_j=\varphi(t_j)$ for $j\ne i$, and $\bar y_s=\varphi(y_s)$. The adapted-basis input identifies $(\bar t_{j\ne i},\bar y)$ as a transcendence basis of $S/k_2$ and gives finite generation of that field. Let $N=k_2(\bar t_j:j\ne i)\subseteq S$. The full kernel equivalence, combined with compatibility of polynomial evaluation and reduction, gives the embedding $g:L'\to S$ with
$$
g(p_j)=\varphi(\eta_j),\qquad g(w'_o)=\varphi(w_o).
$$
For the base-change helper it remains to prove algebraicity of $g(p_j)$ over $N$. Apply the adapted-basis input separately to $O_F$ and its residue field $S_F$. The residual field $S_F$ is algebraic over the field generated by $k_2$ and the residues of the nondistinguished $t$ coordinates. In particular each $\varphi_F(\eta_j)$ is algebraic over it. The compatible embedding $\iota$ maps that coefficient field into $N$, by its identity on $k_2$ and the identities on each residual coordinate. Transport the algebraic relation along $\iota$ to deduce algebraicity of $\iota(\varphi_F(\eta_j))=g(p_j)$ over $N$.
For the other algebraicity condition, $N(g(L'))$ contains all the $\bar t_{j\ne i}$ because they belong to $N$, and all the $\bar y_s$ because they are images of the independent fibre generators under $g$. Thus it contains the entire residual transcendence basis over $k_2$, so $S$ is algebraic over it. This is the use of the residual basis at lines 491 and 507–510.
The helper gives general type of $S/N$; the final imported specialization result [P.M57935 8–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57935.lean#L8-L12), original `w860388`, applies to the adapted combined basis, the surjective local map and the chosen nondistinguished residues. Its conclusion is general type of $L/F$. It is a separate earlier input of `w277558`, not a consequence of the kernel equivalence alone. Compare [reading base change](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L63-L93) and [reading residue specialization](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L450-L515).

### Why an adapted basis gives a discrete valuation and a residual basis

The adapted-basis input invoked at P.M87110 454 and 477 is the theorem [P.M80735 59–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80735.lean#L59-L76), original `w102785`. It uses the definition P.M32657 22–23 with a finite transcendence basis $u$ of the finitely generated extension $K/k$ and a distinguished coordinate $u_i$. The assumptions say $v(u_i)<1$ and that every nonzero polynomial not involving $i$ evaluates to a unit. They do not assert that the given valuation is discrete. The following dimension argument supplies that conclusion and the description of the residue field.

**Remove the distinguished variable from a relation.** In [P.M45332 9–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L9-L50), `split` decomposes any polynomial $P$ as
$$
P=X_i Q+\operatorname{rename}(R)
$$
with $R$ a polynomial indexed only by the coordinates other than $i$. The proof is by polynomial induction, distributing addition and splitting multiplication by a variable according to whether that variable equals $i$. The separate evaluation lemma puts every polynomial value in $O$ when the coordinates and base scalars belong to $O$.
Suppose $u_i\ne0$, $x_j\in O$ for a finite family, and
$$
\sum_j P_j(u)x_j=0,\qquad P_{j_0}\ne0.
$$
Apply the decomposition to every $P_j$. Then
$$
\sum_j R_j(u_{l\ne i})x_j=-u_i\sum_jQ_j(u)x_j.
$$
If some $R_j\ne0$, the right-hand sum after removing $u_i$ is integral. Therefore the valuation of the left-hand side is at most $v(u_i)$, as required by `v040221`.
If every $R_j=0$, cancel the nonzero $u_i$ in the relation to obtain $\sum_j Q_j(u)x_j=0$. The coefficient $Q_{j_0}$ is nonzero and is a proper divisor of $P_{j_0}$ by the nonunit $X_i$. The source applies well-founded induction on this divisibility relation for the fixed index $j_0$. This handles the possibility that arbitrarily many powers of the distinguished variable initially divide the coefficients, without choosing a bound on their degrees.
For a single element $x_0=1$, this lemma proves algebraic independence of $u$ whenever $u_i\ne0$, $v(u_i)<1$ and all nonzero polynomials in the other variables have valuation one (P.M45332 52–58). Indeed a nonzero polynomial relation would give a nonzero $R_0$ with $1=v(R_0(u_{l\ne i}))\le v(u_i)<1$.

**Replace the distinguished coordinate.** In [P.M80735 22–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80735.lean#L22-L57) the injective variable inclusion of the complement of $i$ identifies its nonzero polynomial evaluations with unit evaluations from the adaptedness hypothesis. Constants and coordinate variables show that $k\subseteq O$ and all $u_j\in O$. Now replace $u_i$ by any $\pi\ne0$ of valuation less than one. The other coordinates are unchanged. The preceding independence criterion proves independence of the new tuple; it has the same size as the original transcendence basis and hence is also a basis. A polynomial avoiding $i$ has the same evaluation before and after the replacement, as the evaluation congruence on its variable set proves. This yields adaptedness for the new tuple, with the same distinguished index. No uniformizer hypothesis on $\pi$ is needed for this lemma.

**Use finite degree to obtain short valuation relations.** Let $d=[K:k(u)]$. The extension is finite because $K/k$ is finitely generated and $K/k(u)$ is algebraic. For $n=d+1$, any $n$ elements $x_j$ of $O$ are linearly dependent over $k(u)$. Linear independence over the coordinate algebra $k[u]$ would imply linear independence over its fraction field $k(u)$, so the same family is dependent over $k[u]$. This provides polynomial coefficients $P_j$, at least one nonzero, satisfying the relation above.
The lemma `dim` in [P.M45332 60–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L60-L79) applies `v040221` and obtains, for every such family, coefficients in the remaining variables satisfying
$$
\exists j\ (R_j\ne0),\qquad
v\!\left(\sum_jR_j(u_{l\ne i})x_j\right)\le v(u_i).
$$
The constant $n$ depends on the field degree for the particular chosen basis. It need not be a single degree bound for every replacement of $u_i$.

**Finiteness of value intervals.** The value group of the valuation associated to the subring is equipped with a surjective valuation map. In [P.M45332 81–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L81-L102), suppose infinitely many values satisfy $v(u_i)<\gamma\le1$. Choose $n$ distinct such values and elements $x_j$ with precisely these values. The elements are integral, so the relation from `dim` applies. Among indices with $R_j\ne0$, choose an index $a$ with maximal $v(x_a)$. Each nonzero coefficient evaluation has valuation one, while every zero coefficient has valuation zero. Therefore $R_a(u_{l\ne i})x_a$ has strictly larger valuation than every other summand. The equality clause in the nonarchimedean sum lemma gives
$$
v\!\left(\sum_jR_j(u_{l\ne i})x_j\right)=v(x_a)>v(u_i).
$$
This contradicts the relation bound. Thus the interval is finite.
Given an arbitrary $t\ne0$ with $v(t)<1$, first replace $u_i$ by $t$ using P.M80735 46–57 and repeat this argument for the replaced basis. This proves finiteness of $\{\gamma:v(t)<\gamma\le1\}$ for every such $t$; the use of replacement is essential to the quantifier in `w630540`.

**Principal ideals and a uniformizer.** Given a subset $T\subseteq O$ with a nonzero element $x$, [P.M45332 104–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L104-L129) chooses an element of maximal value in $T$. If $v(x)=1$, choose $x$. Otherwise restrict to elements with value at least $v(x)$: their values lie in a finite interval including its lower endpoint, so there is a maximum. For a nonzero ideal of $O$, apply this to its underlying set. An element of maximal value divides every element of the ideal inside $O$, by the valuation-ring divisibility criterion. Hence every nonzero ideal is principal, and the zero ideal is principal as well. Since the nonzero element $u_i$ is a nonunit, the ring is not a field. This proves the discrete-valuation-ring conclusion of `w630540`.
Apply the same maximum argument to the set of elements with valuation strictly less than one. The maximizing element is nonzero because its value is at least $v(u_i)>0$. It satisfies exactly the uniformizer predicate of P.M32657 24: nonzero, valuation less than one, and maximal value among all elements of value less than one. Replacement by this element preserves adaptedness. The proof of the additional Jacobian determinant bound (P.M32657 45 and P.M38759 95) in P.M80735 72–74 uses the earlier theorem P.M80735 9–17 and the one-dimensional valuation lemma there; the specialization argument uses neither that estimate nor a new derivation choice.

**A finite extension of the residual rational function field.** For a surjective local homomorphism $\varphi:O\to S$ over $k$, write $\bar u_j=\varphi(u_j)$ for $j\ne i$. Polynomial induction in [P.M45332 131–167](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L131-L167) verifies that evaluating any polynomial in these residues is the image of its integral evaluation at the original tuple. Nonzero polynomials at the original remaining coordinates evaluate to units, which cannot map to zero. Hence the residues are algebraically independent over $k$.
Use the relation supplied by `dim` for $n=d+1$ integral elements. Its valuation is at most $v(u_i)<1$. If $S$ had an independent family of $n$ elements over $k(\bar u_{j\ne i})$, surjectivity would lift it to such integral elements $x_j$. Reduction of the relation gives
$$
\sum_j R_j(\bar u_{l\ne i})\varphi(x_j)=0.
$$
At least one coefficient is nonzero by the independence of the residues and the nonzero-polynomial condition on the relation. This contradicts the supposed independence. Thus $[S:k(\bar u_{j\ne i})]<n$, in particular this extension is finite.
The field generated by the residues is finitely generated over $k$, so $S/k$ is finitely generated as well, and algebraicity over that generated field upgrades the independent residue tuple to a transcendence basis. This proves the last clause of P.M32657 44–47 used in the specialization argument for both $O_F$ and $O$. See [reading relation, valuation and residue arguments](../Edition/P/AdditionalResults/A/AdaptedBasesAndDiscreteValuations.lean) and [reading adapted-basis assembly](../Edition/P/AdditionalResults/V/ValuationAdaptedBasisProperties.lean#L28-L82).

### Normalized places, residue maps and the ramification–inertia sum

The discrete-place machinery used in the tower valuation data has a separate normalization step.
An adapted basis, as above, can yield a discrete valuation ring without initially specifying a normalized valuation.
In [P.M73450 10–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73450.lean#L10-L38) the places w877358, reading IndexSet, already have a surjective multiplicative valuation into $\mathbb Z^{\mathrm m0}$, the multiplicative integers with a zero adjoined.
Write $v(x)$ for the value and $o_v(x)$ for the integer order w877358.v121985.
For nonzero $x$ the relation is $v(x)=\exp(-o_v(x))$.
The order is assigned zero at the field element zero in the source, so the usual additive-valuation formulas at nonzero elements must not be applied indiscriminately to zero.
In particular the place ring $O_v$ consists of zero together with the nonzero elements of nonnegative order.
The value of every nonzero scalar from the base field $k$ is one.

The tower condition in [P.M34253 104–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M34253.lean#L104-L109) requests a finite selection of extensions with $2\le e\le e_0$, the ramification relation w070328 and a compatible residue map of prescribed degree. The degree identity below sums over *all* extensions of the place.
The valuation ring and reduction map used here appear in [P.M82773 717–729](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L717-L729).
The following lemmas explain why these are the correct quantities and give the sum over places in a finite separable extension.
They are not a further criterion for constructing adapted bases.
See [P.M82773 719–731](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L719-L731).

#### Restricting a normalized place to a subfield

Let $\varphi:K\to L$ be a $k$-algebra embedding and let $w$ be a normalized place of $L$ over $k$.
The relation w070328 between $w$, a normalized place $v$ of $K$, and a natural number $e$ is
$$
e>0,\qquad
o_w(\varphi(a))=e\,o_v(a)\quad(a\in K).
$$
It records the ramification index, so restriction is not in general equality of normalized orders.
Write $d(\varphi)=\dim_{\varphi(K)}L$, the source's growthRate with finrank convention.
The hypothesis $0<d(\varphi)$ implies finite dimensionality of $L$ over the field range of $\varphi$.
It is retained in the restriction existence theorem.

The first step w505952 in [P.M82773 733–766](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L733-L766) asserts that some element of the image of $K$ has nonzero order under $w$.
Suppose instead that all image elements have order zero.
Choose a uniformizer $\pi$ of $w$, with order one; it is nonzero.
It is integral over $\varphi(K)$ by finite dimensionality.
Its minimal polynomial over that field has nonzero constant coefficient, by integrality and $\pi\ne0$.
Every nonzero coefficient of the polynomial, mapped into $L$, has order zero by the assumed trivial restriction.
Here “order at least $n$” means $x=0$ or $o_w(x)\ge n$. This matters for vanishing terms since the assigned order of zero is zero.
All coefficients, including zero, satisfy the order bound at $n=0$.
In the relation obtained by evaluating the minimal polynomial at $\pi$, each positive-degree summand has order at least one.
The lower bound follows from multiplication of the order-bound predicates, and from $i+1\ge1$ for its positive powers.
Their finite sum also has order at least one by the valuation sum inequality.
The polynomial relation expresses the nonzero constant coefficient as the negative of that sum.
Negation retains the bound.
This would force the constant coefficient to have order at least one, contradicting its order zero.
Thus the restricted order is nontrivial.

Uniqueness w143867 in [P.M82773 768–793](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L768-L793) is proved before existence.
Suppose $(v,e)$ and $(v',e')$ both satisfy the ramification relation with $w$.
Evaluating their common equality on a uniformizer $\pi_v$ of $v$ gives
$$
e=e'o_{v'}(\pi_v).
$$
Evaluating on a uniformizer $\pi_{v'}$ of $v'$ similarly gives
$$
e'=e\,o_v(\pi_{v'}).
$$
Since both indices are positive integers, the orders on the right are positive integers.
The first equation implies $e\ge e'$ and the second $e'\ge e$.
Hence $e=e'$.
Cancelling that nonzero integer in the relation for arbitrary $a$ gives $o_v(a)=o_{v'}(a)$.
For nonzero $a$ these orders determine the multiplicative values; at zero both valuations are zero.
Extensionality of normalized place objects yields $v=v'$.
This proof uses normalization of both orders, not only the fact that they give the same valuation ring.

The construction w286440 in [P.M82773 795–857](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L795-L857) assumes $e>0$ and a witness $b\in K$ with $o_w(\varphi(b))=e$, and that $e$ divides $o_w(\varphi(a))$ for every $a\in K$.
Define a new multiplicative valuation by
$$
V(a)=
\begin{cases}
0,&a=0,\\
\exp(-o_w(\varphi(a))/e),&a\ne0.
\end{cases}
$$
The quotient in this definition is exact integer division.
The witness $b$ is nonzero since zero has assigned order zero.
For nonzero products, the order-addition formula and divisibility by $e$ give $V(ab)=V(a)V(b)$.
Products with zero are handled directly by the first clause of the definition.
The image of one has order zero, so $V(1)=1$.
For the sum inequality first handle zero summands and zero sum separately.
For nonzero $a,c,a+c$, the order inequality in $L$ gives
$$
\min\{o_w(\varphi(a)),o_w(\varphi(c))\}
\le o_w(\varphi(a+c)).
$$
Division by the positive $e$ preserves this inequality.
Taking the exponential of the negated quotient converts it to the required multiplicative valuation inequality.
The base scalar condition follows from commutation of $\varphi$ with the embeddings of $k$ and the base scalar condition for $w$.

Surjectivity is an essential further check.
The value zero is obtained at zero.
Given a nonzero target value $z$, the element $b^{-\log z}$ maps to $z$:
the order of its image under $\varphi$ is $-e\log z$ by the integer-power formula.
Thus the new valuation is surjective and defines a normalized place $v$.
Its order is $o_w(\varphi(a))/e$ for every nonzero $a$, with the designated zero convention for $a=0$.
This proves the required ramification relation.

For the existence theorem w171239 in [P.M82773 859–894](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L859-L894), choose the smallest positive natural number $e$ attained by $o_w(\varphi(b))$.
A positive order exists by w505952: if the nonzero order it supplies is negative, invert the corresponding element.
Minimality of $e$ proves the divisibility hypothesis of w286440.
For nonzero $a$, consider
$$
c=a b^{-\lfloor o_w(\varphi(a))/e\rfloor},
$$
where the quotient is the integer Euclidean quotient by positive $e$.
Its order after embedding is the remainder of $o_w(\varphi(a))$ modulo $e$.
That remainder is nonnegative and strictly less than $e$.
If positive, it would contradict the choice of $e$.
Thus it is zero; the zero field element also has order divisible by $e$.
Apply w286440 and then the uniqueness lemma to get the unique pair $(v,e)$.
The statement does not choose an arbitrary scaling of the restricted valuation.
See [reading restriction and uniqueness](../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L735-L901).

#### Integral elements and the induced map on residues

In [P.M82773 895–938](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L895-L938), w321903 expresses membership in the place ring using the zero-or-nonnegative-order condition.
For a ramification relation with $e>0$, injectivity of $\varphi$ and the order scaling show that
$$
\varphi(a)\in O_w\quad\Longleftrightarrow\quad a\in O_v.
$$
The same reasoning with strict positivity for nonzero elements shows that the maximal ideal of the smaller valuation ring is the contraction of the larger maximal ideal.
The source constructs the restricted ring map $O_v\to O_w$ using the forward membership implication.
To prove that it is a local homomorphism, let the image of $a\in O_v$ have a multiplicative inverse in $O_w$.
Then $a\ne0$.
The inverse in $L$ equals $\varphi(a^{-1})$ by the field homomorphism laws.
Reflection of membership in the valuation ring puts $a^{-1}$ in $O_v$.
Hence $a$ is a unit in $O_v$, proving the local-homomorphism condition.

The residue field $\kappa(v)$ is a $k$-algebra by the map of $k$ into $O_v$ and reduction.
The scalar images lie in the ring: zero does, and every nonzero scalar has value one.
The source's function v040221 on all of $K$ is reduction for elements of $O_v$ and zero for elements outside $O_v$.
It is not asserted to be a field homomorphism on all of $K$.
Denote it by $\operatorname{red}_v$.
The residue-field map of the local homomorphism is a $k$-algebra embedding $\psi:\kappa(v)\to\kappa(w)$.
Compatibility with the base field follows by computing on the residues of the scalar images.
For $a\in O_v$, compatibility of the residue maps gives
$$
\psi(\operatorname{red}_v(a))=\operatorname{red}_w(\varphi(a)).
$$
For $a\notin O_v$, membership reflection puts $\varphi(a)$ outside $O_w$ as well, and both sides are zero by the convention defining reduction.
This is exactly the all-elements compatibility in w802534; it is the property used in the subsequent inertia-degree condition.
See [reading residue map construction](../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L902-L945).

#### Recovering the normalized valuation from its valuation ring

The next passage, w748488 in [P.M82773 1099–1144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1099-L1144), treats two surjective valuations into $\mathbb Z^{\mathrm m0}$ on the same field.
If their valuation subrings agree, valuation equivalence gives agreement of all comparisons of values.
The aim is equality of the actual functions, which does not follow from equivalence without normalization.

Choose $\pi_1,\pi_2$ whose values under the respective valuations are $\exp(1)$.
Both have value strictly greater than one under both valuations, by equivalence.
Any value greater than one in the multiplicative integer group is at least $\exp(1)$.
Thus $v_1(\pi_1)\le v_1(\pi_2)$.
Transfer this comparison by equivalence to get $v_2(\pi_1)\le v_2(\pi_2)=\exp(1)$.
The reverse bound follows since $v_2(\pi_1)>1$.
It follows that $v_2(\pi_1)=\exp(1)$.
For nonzero $x$, put $n=\log v_1(x)$.
The value under $v_1$ of $x(\pi_1^n)^{-1}$ equals one.
The two comparisons giving equality with the value of one transfer to $v_2$, so this element has value one under $v_2$ too.
Since the valuations agree on $\pi_1$, multiplication gives
$$
v_2(x)=\exp(n)=v_1(x).
$$
The zero element is a separate immediate case.
Notice the use of a value $\exp(1)$ in this comparison proof, in contrast to a uniformizer of order one which has value $\exp(-1)$.

In w820517, [P.M82773 1147–1168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1147-L1168), a unit of $O_v$ has value one because both it and its inverse have values at most one and their product has value one.
Conversely, if an integral element has value one, it is nonzero and its field inverse also has value one.
The field inverse therefore lies in $O_v$ and gives a unit witness.
This proves the unit criterion without reference to a chosen generator of the maximal ideal.

Theorem w261507 in [P.M82773 1171–1229](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1171-L1229) then establishes that $O_v$ is a discrete valuation ring.
Surjectivity supplies a nonzero $\pi$ with value $\exp(-1)$, hence order one and membership in the place ring.
It is not a unit by the preceding criterion.
If $\pi=ab$ with $a,b\in O_v$, the two factors are nonzero.
Their integer orders are nonnegative and sum to one.
One of the orders must be zero, so one of the factors is a unit.
Thus $\pi$ is irreducible.
For any nonzero $x\in O_v$, let $n=o_v(x)$, a nonnegative integer.
The ratio $x/\pi^n$ is nonzero and has order zero, hence value one.
It belongs to $O_v$ and is a unit.
The resulting factorization $x=u\pi^n$ is exactly the unit-times-power condition of the DVR criterion invoked by the source.
No assumption of Noetherianity of the valuation ring is made before applying that criterion.
In particular the ring is not a field and its maximal ideal is nonzero, by w521298.

For a height-one prime $p$ of this ring, the associated normalized valuation equals $v$.
Indeed the prime-localized valuation ring contains $O_v$.
It is proper since the height-one valuation is nontrivial.
An overring of a rank-one valuation ring that is a proper valuation ring must equal it, by the valuation-subring equality lemma used in w926566.
The two valuations are surjective and their subrings agree.
Apply w748488 to obtain equality of the valuations themselves.
See [reading normalized equality and DVR construction](../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1106-L1257).

#### Places above a given place and height-one primes

Fix an extension $L/K$ over $k$ and a place $v$ of $K$.
Let $S$ be a Dedekind domain realizing the integral closure of $O_v$ in $L$, with fraction field $L$ and the compatible algebra structures in the source.
For a place $w$ of $L$ lying above $v$ with ramification index $e$, w689151 in [P.M82773 1251–1274](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1251-L1274) gives both weak and strict comparison with one:
$$
v(a)\le1\Longleftrightarrow w(a)\le1,\qquad
v(a)<1\Longleftrightarrow w(a)<1.
$$
The element on the right is the image of $a$ in $L$.
The proof translates to the zero-or-order conditions and uses positivity of $e$ to preserve nonnegativity and strict positivity.
This is the valuation form of the two ring and maximal-ideal comparisons.

In w151543, [P.M82773 1276–1296](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1276-L1296), any height-one prime $P$ of $S$ supplies a normalized valuation $P.\mathrm{valuation}$ of $L$.
Its surjectivity is the height-one-prime valuation theorem.
To make it a place over $k$, check the base scalar condition.
For $c\ne0$ in $k$, both $c$ and $c^{-1}$ come from $O_v$ and therefore from $S$.
The height-one valuation of each is at most one.
Their product has value one, so each has value one.
Thus the height-one valuation defines a place over $k$ with exactly the prescribed normalized valuation.

The converse correspondence w447767 in [P.M82773 1298–1372](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1298-L1372) starts with $w$ and a ramification relation over $v$.
The inclusion $O_v\to O_w$ follows from the weak comparison.
Every element $s\in S$ is integral over $O_v$.
Map its integral relation into $O_w$ using that inclusion and the compatible field maps.
The image of $s$ in $L$ is integral over $O_w$.
Since a valuation subring is integrally closed, the image belongs to $O_w$.
Hence there is a restricted ring map $\sigma:S\to O_w$.

Take the inverse image $P$ of the maximal ideal of $O_w$ under $\sigma$.
It is prime and has the membership description
$$
s\in P\Longleftrightarrow w(s)<1.
$$
Here the equivalence with the maximal ideal uses equality of strict comparisons for a valuation and the associated valuation-subring valuation.
To see that $P$ is nonzero, take a uniformizer of $v$ in $O_v$.
Its image in $S$ has value strictly less than one in $L$ by the strict comparison.
It therefore belongs to $P$.
That image cannot be zero because its composite image in $L$ is the nonzero uniformizer embedded from $K$.
So $P$ defines a height-one prime of the Dedekind domain.
For every $a\in O_v$, its image belongs to $P$ precisely when its value under $w$ is strictly less than one.
The strict comparison says this is equivalent to membership in the maximal ideal of $O_v$.
This proves that $P$ lies over that maximal ideal.

The localized valuation ring $S_P$ is contained in $O_w$.
Represent an element of $S_P$ by $a/s$ with $a\in S$, $s\notin P$.
Both images have value at most one, and avoidance of $P$ makes $w(s)=1$.
Thus the ratio has value at most one and belongs to $O_w$.
The place ring $O_w$ is proper because the inverse of its uniformizer does not lie in it.
The same valuation-subring equality lemma as above now gives equality of $S_P$ and $O_w$.
Both corresponding normalized valuations are surjective.
Apply w748488 to identify $w$ with $P.\mathrm{valuation}$ as functions on $L$.
This proves the converse prime correspondence without assuming that a normalized valuation is determined by a field embedding alone.
See [reading the prime-over-place correspondence](../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1258-L1379).

#### Identifying ramification and inertia with the indices of the integral closure

For a height-one prime $P$ above the maximal ideal $p$ of $O_v$, suppose that $w$ is its normalized valuation.
The theorem w688545 in [P.M82773 1374–1390](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1374-L1390) applies the Dedekind-domain valuation formula for a prime lying above $p$.
The base height-one valuation equals $v$ by w926566.
The ramification index of $P$ over $p$ is positive, by the nonzero-prime and lies-over hypotheses.
Taking integer orders in the multiplicative valuation formula gives
$$
o_w(a)=e(P/p)o_v(a)\qquad(a\in K).
$$
Thus the ramification relation holds with the actual ideal-theoretic index.

In w754989, [P.M82773 1392–1469](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1392-L1469), let $\psi:\kappa(v)\to\kappa(w)$ be any compatible $k$-algebra embedding as in the residue construction.
The desired equality is
$$
d(\psi)=f(P/p),
$$
where the right side is the inertia degree of the ideal extension.
First map $S$ to $O_w$ by inclusion and then reduce modulo the maximal ideal.
The resulting ring map vanishes on $P$, since elements of $P$ have value less than one under $P.\mathrm{valuation}=w$.
It induces a ring map
$$
j_0:S/P\longrightarrow\kappa(w).
$$
The domain is a field, since a height-one prime in the Dedekind domain is maximal, so the map is injective.
For surjectivity, choose an integral lift $y\in O_w$ of a given residue.
Membership in $O_w$ is the condition that the prime valuation of $y$ is at most one.
The localization theorem for the prime supplies $n,d\in S$ with $d\notin P$ and $n=yd$ after inclusion into $L$.
The reduction of $d$ is nonzero by the prime membership criterion.
Consequently the reduction of $y$ is the image under $j_0$ of $(n\bmod P)(d\bmod P)^{-1}$.
This proves surjectivity and gives a field isomorphism $j:S/P\simeq\kappa(w)$.

Similarly the injection $\psi$ gives an isomorphism $i:\kappa(v)\simeq\psi(\kappa(v))$ onto its field range.
These two field isomorphisms intertwine the maps from the base residue field into the two upper residue fields.
To check the compatibility, represent an element of $O_v/p$ by $a\in O_v$.
Its image under $\psi$ is the residue of its image in $O_w$ by the all-elements compatibility hypothesis.
The ideal lies-over quotient formula says that its image in $S/P$ is the class of the image of $a$ in $S$.
Applying $j$ gives the same residue in $\kappa(w)$.
This is the commutative square needed for invariance of finrank under the two field equivalences.
The definition of inertia degree in terms of the quotient-field extension and the definition of $d(\psi)$ now give the equality.
It is obtained for every compatible residue embedding; the theorem does not choose a degree that depends on a particular representation of the map.
See [reading ramification and residue degree](../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1381-L1476).

#### Summing over the finite family of extensions

The final finite-extension theorem w160785 in [P.M82773 1471–1552](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1471-L1552) assumes $L/K$ finite-dimensional and separable.
Start with the DVR structure of $O_v$.
Its integral closure $S$ in $L$ is a Dedekind domain, with fraction field $L$ and finite torsion-free module structure over $O_v$, by the finite separable integral-closure theorems.
The base maximal ideal $p$ is nonzero by w521298.
The Dedekind-domain ramification–inertia theorem therefore applies:
$$
\sum_{P\mid p}e(P/p)f(P/p)=[L:K].
$$
The source takes the finite set of primes over $p$ supplied by primesOverFinset.
Each such prime is nonzero since its contraction is $p\ne0$.
It may thus be treated as a height-one prime of $S$.

Choose for every height-one prime $P$ the normalized place $W(P)$ supplied by w151543.
The map $W$ is injective, because distinct height-one primes have distinct normalized prime valuations.
The finite set $\mathcal S$ of places is the image of the finite primes-over set under this map.
To define indices on the entire type of places, the source assigns to $w$ the ideal of its unique preimage under $W$ if that preimage exists, and the zero ideal otherwise.
On $W(P)$ this assignment returns exactly $P$, by injectivity.
Define $e(w),f(w)$ using the ramification and inertia indices of this assigned ideal.
The values outside $\mathcal S$ play no role in the sum.

If a place $w$ satisfies the ramification relation with $v$ for some $e'$, the converse prime correspondence gives $P$ lying above $p$ with $w=W(P)$.
This implies $w\in\mathcal S$.
Both $e'$ and the ideal ramification index give the order of the embedded base uniformizer, whose order under $v$ is one.
Hence $e'=e(w)$.
Conversely, for $w\in\mathcal S$, the corresponding prime is above $p$, and w688545 verifies the ramification relation at $e(w)$.
This proves the equivalence characterizing all extensions and their indices.
The inertia lemma w754989 identifies $f(w)$ with $d(\psi)$ for any compatible residue map, and positivity of the ideal inertia index gives $f(w)>0$.
Finally the sum over the image $\mathcal S$ equals the sum over the primes above $p$ by injectivity of the prime-to-place map.
The Dedekind-domain equality proves
$$
\sum_{w\in\mathcal S}e(w)f(w)=[L:K].
$$
This is equality, not merely the fundamental inequality, under the specific finite-dimensional separable hypotheses.
The separate residue-map existence result ensures that these inertia degrees are realized by compatible residue embeddings.

The theorem w794760 in [P.M82773 1554–1584](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1554-L1584) rewrites the result for a general $k$-algebra embedding $\varphi:K\to L$ with $d(\varphi)>0$ and separability over $\varphi(K)$.
Equip $L$ with the $K$-algebra structure from $\varphi$.
The scalar tower over $k$ follows from the base-field commutation property of $\varphi$.
The field $K$ is isomorphic to $\varphi(K)$ by the embedding, restricted to its image.
This isomorphism intertwines the new structure map $K\to L$ with inclusion of the field range into $L$.
Invariance of finrank and separability under these field equivalences gives
$$
[L:K]=d(\varphi),\qquad L/K\text{ separable}.
$$
The positive finrank implies finite dimensionality.
Apply w160785 to this algebra structure and identify its structural algebra homomorphism with $\varphi$.
The same finite family, indices, and compatible-residue-degree condition now yield the sum $d(\varphi)$.
This is the form of the result usable for the inclusions of successive intermediate fields in the tower.
See [reading the finite ramification–inertia sum](../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1478-L1591).

### Following the earlier residue-to-general-type theorem

The last input of the specialization proof is itself assembled from earlier results. In P.M57935 13 and [P.M27670 7–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27670.lean#L7-L8), the theorem `w448930` obtains the predicate P.M57935 8–12 from adapted-basis properties, stability of general type under base change, descent of general type, and `FieldExtensionTransfer`. It calls `w265582` in P.M68301 rather than proving a new property of an arbitrary specialization. The following details explain this dependency and the role of finite generation in the call.

**Comparison inside a common ambient field.** The comparison uses [`mid` in P.M68301 25–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L25-L51) and [`swap` in P.M68301 127–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L127-L133). In `swap` both $k_1$ and $k_2$ have characteristic zero. Let $K_1/k_1$ and $K_2/k_2$ embed into $E$ with a common coefficient field $F\subseteq E$ containing the images of both bases. The embeddings are compatible with the specified coefficient maps. Assume $K_2/k_2$ is finitely generated, a tuple $y$ is a transcendence basis of $K_2/k_2$ and its image is a transcendence basis of $E/F$. Assume also that $f_2(y)$ is contained in $f_1(K_1)$, and $f_1(K_1)$ is contained in $F(f_2(K_2))$.
Set $T=F(f_2(K_2))$ and restrict both embeddings to $T$. A finite generating set of $K_2/k_2$ maps to a generating set of $T/F$, so that extension is finitely generated. The basis $f_2(y)$ lies in $F(f_1(K_1))$; consequently $T$ is algebraic over $F(f_1(K_1))$. The equality of basis cardinalities gives
$$
\operatorname{trdeg}_F T=\operatorname{trdeg}_{k_2}K_2.
$$
The first imported general-type theorem transfers general type from $K_1/k_1$ to $T/F$, using algebraicity over the image-generated field. The second descends it to $K_2/k_2$, using generation of $T$ by $F$ and the image of $K_2$ and the displayed equality of transcendence degrees. These are the two separate applications in `swap`; the mere existence of two embeddings in $E$ does not suffice.

**Remove the nondistinguished base variables.** In [P.M68301 257–309](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L257-L309), original `w265582`, write $k\subseteq\Omega\subseteq R$ for the tower, $t$ for the base transcendence basis of $\Omega/k$, $i$ for its distinguished index, and $y$ for the fibre coordinates. The adaptedness of $(t,y)$ gives the finite-generation conclusion and the residual transcendence basis in $S$. Introduce
$$
k_1=k(\bar t_j:j\ne i)\subseteq S,\qquad
k_2=k(t_j:j\ne i)\subseteq\Omega.
$$
The residues $\bar t_j$ and $\bar y$ together form an independent tuple over $k$. For a quotient $P(t_{j\ne i})/Q(t_{j\ne i})$ with $Q\ne0$, the denominator has valuation one and the numerator is integral. The zero-polynomial denominator branch gives zero under the field division convention. Hence the whole field $k_2$ maps into $O$, and reduction defines a field embedding of $k_2$ in $S$ over $k$. Its image lies in $k_1$, because the image of each generator is the corresponding residue. The proof constructs the algebra structures explicitly from this map; it does not identify the original base variables with their residues inside $R$.
The tuple $\bar y$ is a transcendence basis of $S/k_1$: independence follows by separating the independent combined residual tuple into the two blocks, and algebraicity follows from the full residual basis. It is also a basis of $S/k_2$ for the newly defined coefficient map. Independence restricts from $k_1$ to $k_2$, while algebraicity follows because the residues of all nondistinguished base coordinates are already images of $k_2$.
Apply `swap` with the common coefficient field $k_1$ and both ambient embeddings the identity of $S$. The two transcendence-basis statements and finite generation show that general type of $S/k_1$ implies general type of $S/k_2$.

**Reduce to a single base parameter.** The lemma [P.M68301 56–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L56-L82), original `v255836`, proves independence of a tuple formed from integral lifts of independent residues and one nonzero element $a$ of valuation less than one. First the polynomial evaluation identity under reduction implies that every nonzero polynomial in the lifts evaluates to a unit. If $a$ were algebraic over their generated algebra, the nonzero-element algebraicity lemma would give $a b=c\ne0$, with $b$ in the algebra obtained by adjoining $a$ and $c$ in the original generated algebra. Since the algebra of the lifts and $a$ lie in $O$, $b\in O$. The value of $ab$ is less than one, whereas $c$ is a unit, a contradiction.
Apply this with base $k_2$ and $a=t_i$. The tuple $(t_i,y)$ is independent over $k_2$. Algebraicity of $R$ over its generated field follows from the original basis $(t,y)$: all the omitted $t_j$ lie in $k_2$. Thus it is a transcendence basis of $R/k_2$. Likewise $y$ is a transcendence basis of $R/\Omega$, by independence of $(t,y)$ and the fact that $\Omega$ is algebraic over $k(t)$ (P.M68301 187–193). In particular the distinguished coordinate is the only remaining base parameter over $k_2$. It is killed by the local residue map. These are the basis and vanishing hypotheses of `v579514` in lines 200–256, now with $k_2$ in place of $k$.

**Descend the finite set of required lifts to algebraic-number coefficients.** For the one-parameter argument, temporarily use $k$ for its coefficient field, write $a$ for the distinguished parameter, and retain the independent tuple $y$. The residual extension $S/k$ is finitely generated. Choose a finite generating set $G$ and integral lifts $b_g$ by surjectivity of the residue map. The field $R$ is algebraic over $k(a,y)$. The lemma [P.M68301 83–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L83-L95), original `v804236`, chooses a transcendence basis of $k/\mathbb Q$ and combines it with $(a,y)$. The finite-character property of algebraic dependence applied to the finite set of lifts produces a finite subfamily $s$ from that basis of $k/\mathbb Q$ such that every $b_g$ is algebraic over the algebra generated by $(a,y,s)$ over $\mathbb Q$.
The lemma in lines 96–98 gives independence of $(a,y,s)$ over the algebraic-number field once the indicated embeddings into a common characteristic-zero field have been fixed. It uses independence of $s$ over $\mathbb Q$ and independence of $(a,y)$ over $k$, then extends the base by an algebraic extension of $\mathbb Q$. This is why the auxiliary algebraic-number coefficient field does not destroy independence.

Pass to $E=\overline R$, and use [P.M68301 99–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L99-L103) to extend the valuation-ring map to a valuation subring $V$ of $E$ with a homomorphism $\xi:V\to\overline S$. The zero kernel test is $\xi(b)=0$ exactly when $v_V(b)<1$. This is obtained by applying the original valuation-extension theorem to the image of $O$ in $E$; in particular no surjectivity of $\xi$ onto all of $\overline S$ is assumed.
Inside $E$ put
$$
\Omega_1=\overline{\mathbb Q}(a,s),\qquad
L_1=\Omega_1(y,b_g:g\in G).
$$
Here $\overline{\mathbb Q}$ denotes the specified embedded algebraic-number field. The relative algebraic closure $F$ of $\Omega$ in $E$ contains $\Omega_1$: it contains $a,s$ and the algebraic-number field, whose elements are algebraic over $\Omega$. The tuple $y$ is independent over $F$, hence over $\Omega_1$. The finite-lift algebraicity statement implies $L_1/\Omega_1(y)$ is algebraic. Therefore $y$ is a transcendence basis of $L_1/\Omega_1$ and also of $F(R)/F$. The displayed generators show finite generation of $L_1$ over $\overline{\mathbb Q}$.
Restrict $\xi$ to the preimage valuation ring of $L_1$. Each generator of $G$ in $S$ remains in its image after embedding into $\overline S$, because its lift was included in $L_1$. The original coefficient map is respected on the chosen $s$, and the distinguished parameter is killed. The construction in P.M68301 205–256 supplies precisely the data for `low`, after which `swap` transfers general type of $L_1/\Omega_1$ back to $R/\Omega$ via the common field $F$ inside $E$.

**Apply the remaining field-extension input.** In [P.M68301 135–184](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L135-L184), the auxiliary field $L_1$ has the combined basis $(a,s,y)$ over the embedded algebraic-number field. The nondistinguished coordinates have images in $\overline S$ given by $s$ and the independent residual tuple $\bar y$. Their joint independence over that algebraic-number field follows from the same tower independence argument. A polynomial avoiding $a$ thus evaluates to a unit, by P.M68301 56–70; the nonzero parameter $a$ has value less than one. This gives adaptedness of the displayed combined basis.
Take the actual residue field $S_1$ of the restricted valuation ring. The map to $\overline S$ factors through a field embedding $\rho:S_1\to\overline S$ because its zero kernel is the maximal ideal. The adapted-basis theorem gives finite generation of $S_1$ and the transcendence basis formed by the residues of $s$ and $y$. Set $C=\overline{\mathbb Q}(\bar s)\subseteq S_1$ with the residue-field coefficient structure. Its image under $\rho$ lies in the relative algebraic closure $F_S$ of $k$ inside $\overline S$; the images of the $\bar s$ are the chosen $s\in k$. The image of the tuple of residual $y$ coordinates is the tuple $\bar y$ in $S$, which is a basis over $k$, and is a basis over $F_S$ in the algebraic closure by algebraic base extension.
Every element of $S$ belongs after embedding to $F_S(\rho(S_1))$, since $k$ lies in $F_S$ and all generators in $G$ have lifts in the restricted valuation ring. Apply `swap` to $S/k$ and $S_1/C$, with common coefficient field $F_S$, to deduce general type of $S_1/C$. The supplied `FieldExtensionTransfer` input now gives general type of $L_1/\Omega_1$ from this residual assertion and the adapted basis. This is the call at P.M68301 164. In particular the field-extension input remains a genuine earlier theorem in the dependency chain; the finite coefficient descent does not replace it.
See [reading residue-to-general-type argument](../Edition/P/AdditionalResults/G/GeneralTypeDescentAlongValuations.lean#L133-L315) and [reading assembly](../Edition/P/AdditionalResults/G/GeneralTypeDescentAssembly.lean#L12-L13).

### Selecting a point on a prescribed minimal prime

The auxiliary input `MinimalPrimeBoundedPoints` (P.M16746 42–43) is used at P.M93940 25–26 to obtain bounded subfield generators. Its proof is [P.M02556 173–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L173-L230), original `v044035`. Let $K$ be an uncountable algebraically closed field over $\overline{\mathbb Q}$. Take finite index sets $\iota,\pi$ for the parameters and points with $|\iota|+|\pi|\le s$. The set $S\subseteq K^\iota\times K^\pi$ must be invariant under the bounded vanishing tests of P.M33179 27–28. If two tuples have the same vanishing polynomials among those over $\overline{\mathbb Q}$ satisfying `productCoeff s`, either both belong to $S$ or neither does.

Fix $\kappa\in K^\iota$ and write $A=\{p:(\kappa,p)\in S\}$. In this paragraph $I(p)$ is the kernel of evaluation at $p$ for polynomials over $K$. For each minimal prime $\mathfrak q$ of the vanishing ideal of $A$, the conclusion chooses **one** point $p\in A$ with $\mathfrak q\subseteq I(p)$. Each coordinate $p_l$ has a bounded polynomial relation over the parameters, with a witness of nonvanishing when just the distinguished variable is changed. The conclusion does not require $I(p)=\mathfrak q$.

The component-isolating lemma [P.M02556 55–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L55-L77) (original `v709014`) uses the fibre-ideal bound $B=U(9,s)$. For each other minimal prime $\mathfrak r$, choose a polynomial of degree at most $B$ in $\mathfrak r\setminus\mathfrak q$. If every bounded-degree generator of $\mathfrak r$ belonged to $\mathfrak q$, minimality would force equality. For $\mathfrak r=\mathfrak q$, use $1$. Their product $f$ has degree at most $D=B^2$, is outside $\mathfrak q$, and hence is nonzero somewhere on $A$. If $f(p)\ne0$ for $p\in A$, a minimal prime contained in $I(p)$ must be $\mathfrak q$, since the factor for any other minimal prime would vanish. This proves the required inclusion.

#### The bounded-section construction and the non-freeness test

Here are the auxiliary steps behind the use of the bounded-section
lemma in P.M02556 173–230. Write $k_0=\overline{\mathbb Q}$,
$\mathcal P_h(J)$ for the polynomials on a finite index set $J$
satisfying the original size predicate `productCoeff h`,
and $z\sim_h z'$ for agreement on their vanishing tests.
A set invariant under this equivalence is called a section-defect
set at $h$ in the source. This condition concerns bounded tests,
not equality of the full polynomial evaluation kernels.

**Operations on bounded tests (P.M02556 14–18, 36–41).**
The lemma `w392549` restricts the relation $z\sim_h z'$
along an injective coordinate map $i:J\to J'$.
For a test $P$ on $J$, its renaming along $i$ has the
same size bound, using $1\le h$.
The evaluation of the renamed polynomial at $z$ is the
evaluation of $P$ at $z\circ i$, and likewise for $z'$.
Consequently the inverse image of a section-defect set
under this coordinate restriction is again invariant at $h$
(`w099961`). The complement is invariant by symmetry
of the equivalence (`w413520`).
For $h\ge2$, the coordinate equality $z_i=z_j$ is itself
an invariant condition (`w873941`): the polynomial
$X_i-X_j$ has degree at most one, and its coefficients are
among $0,1,-1$. The source verifies the size predicate also
when $i=j$, in which case the polynomial is zero.

**Free coordinates and the finite exceptional set.**
In [P.M02556 19–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L19-L35), a coordinate $l$ of $z$
is free at $h$ if every $P\in\mathcal P_h(J)$ vanishing at $z$
still vanishes at every replacement of the $l$-th value.
The definition only speaks about tests that are zero at $z$.
To preserve the other tests, the source uses `v852754`.
For a fixed polynomial $P$ with $P(z)\ne0$, specialize
all variables other than $X_l$ at the coordinates of $z$,
and leave $X_l$ as the univariate indeterminate $Y$.
Call the resulting polynomial over $K$ $Q_P(Y)$.
Composition of the two evaluations gives
$$
Q_P(a)=P(z[l\leftarrow a]).
$$
In particular $Q_P(z_l)=P(z)\ne0$, so $Q_P$ is nonzero.
Its zero set is finite.
If the family of size-$h$ tests is finite, form the set
$$
E_l=\bigcup_{\substack{P\in\mathcal P_h(J)\\P(z)\ne0}}
\{a\in K:Q_P(a)=0\}.
$$
It is a finite union of finite root sets.
For a replacement $a\notin E_l$, any test previously nonzero
stays nonzero, by the definition of $E_l$.
Any test previously zero stays zero by freeness.
Thus the full bounded equivalence $z\sim_h z[l\leftarrow a]$
holds outside $E_l$.
This is the lemma `w196953.fin`.
The exceptional set depends on the tuple and the coordinate;
the source requires neither a uniform list of exceptions
nor an explicit cardinal bound on this set.

**Finiteness even when the isolating polynomial varies.**
The following observation in [P.M02556 43–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L43-L53),
`v939934`, is used after projection in the final argument.
For an arbitrary set $A\subseteq K^J$ with finite $J$, put
$$
D_A(f)=\{x\in A:f(x)\ne0\},\qquad
\mathfrak a=\{f\in K[X_J]:D_A(f)\text{ is finite}\}.
$$
The source equips $\mathfrak a$ with the structure of an ideal:
$D_A(0)$ is empty, $D_A(f+g)$ lies in
$D_A(f)\cup D_A(g)$, and $D_A(cf)$ lies in $D_A(f)$
for any polynomial multiplier $c$.
The polynomial ring in the finite variable set is Noetherian.
Take a finite generating set $f_1,\ldots,f_m$ of $\mathfrak a$.
A point $p\in A$ outside every $D_A(f_i)$ has evaluation
kernel containing all the generators, hence all of $\mathfrak a$.
It cannot have $f(p)\ne0$ for any $f\in\mathfrak a$.
Consequently
$$
\{p\in A:\exists f,\ p\in D_A(f),\ D_A(f)\text{ finite}\}
\subseteq\bigcup_{i=1}^m D_A(f_i).
$$
The right-hand side is finite.
Notice that $A$ need not itself be finite or closed,
and the polynomial certifying membership on the left may
vary with the point.

**A bounded tuple of free natural constants.**
In [P.M02556 88–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L88-L121), fix a parameter tuple
$x:\sigma\to K$, an auxiliary index set $\tau$, and suppose
that the size-$h$ test family on $\sigma\sqcup\tau$ contains
at most $N$ polynomials. The goal of `w623496` is to choose
$b:\tau\to\mathbb N$ with each $b_l\le Nh$,
such that all the auxiliary coordinates of $(x,b)$ are free
at $h$ simultaneously.
Here and below a natural constant is mapped into $K$.

For each test $P$, use partial evaluation
$$
R_P(Y)=P(x,Y)\in K[X_\tau].
$$
The composition identity in lines 93–95 gives
$R_P(y)=P(x,y)$ for every $y$.
The total degree of $R_P$ is at most the original total degree:
in each monomial, substituting a constant for a parameter
variable replaces its contribution to degree by zero, while
leaving each remaining variable's exponent unchanged.
Applying the degree bounds to the finite monomial sum
gives $\deg R_P\le\deg P\le h$.

Discard the tests with $R_P=0$ as polynomials and take
$$
H(Y)=\prod_{\substack{P\in\mathcal P_h(\sigma\sqcup\tau)\\R_P\ne0}}
R_P(Y).
$$
This product is nonzero because the coefficient ring is a field.
Its total degree is at most $Nh$ by the number of retained tests
and the bound on each factor.
In particular, its degree in each variable is at most $Nh$.
The map from natural numbers into $K$ is injective:
$K$ contains $k_0$ and has characteristic zero.
The grid $\{0,1,\ldots,Nh\}^\tau$ therefore has $Nh+1$
distinct values available for each coordinate.
If $H$ vanished everywhere on this product of finite sets,
the polynomial evaluation lemma used at line 112 would give
$H=0$, since every individual variable degree is smaller
than the size of its corresponding set.
This contradiction chooses a tuple of natural constants
$b$ at which $H$ is nonzero.

Now if a size-$h$ test vanishes at $(x,b)$ and its partial
evaluation $R_P$ were nonzero, it would be a factor of $H$
vanishing at $b$. Thus $R_P=0$ as a polynomial.
Any replacement of one auxiliary coordinate still has the
same parameter tuple $x$, so the test continues to vanish.
This gives the claimed freeness for every auxiliary coordinate
with one common choice of $b$.
The proof does not choose the constants successively using
the exceptional sets of the previous lemma.

**Projecting predicates and transporting freeness.**
For [P.M02556 124–134](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L124-L134) the field is also
algebraically closed. The equivalence-extension input
allows a witness $w$ attached to one tuple $z$ to be
replaced by a witness $w'$ attached to $z'$:
under the total coordinate-count bound,
$$
z\sim_{U(9,h)}z'
\quad\Longrightarrow\quad
(z,w)\sim_h(z',w')
$$
for some $w'$ and each given $w$.
Thus projection of a section-defect set at $h$ is invariant
at $U(9,h)$ (`w796031`).

The freeness predicate itself is invariant at $U(9,h)$
when $|J|+1\le h$ (`w032519`).
To see the direction of the argument, let $z$ be free
at coordinate $l$ and $z\sim_{U(9,h)} z'$.
Take a test $P$ of size $h$ vanishing at $z'$, and an arbitrary
replacement $w=z'[l\leftarrow a']$.
By weakening the bounded equivalence, $P(z)=0$.
Apply equivalence extension in the direction from $z'$ to $z$
with the single extra value $a'$.
It gives an extra value $a$ at $z$ and equivalence at $h$
of the two enlarged tuples $(z',a')$ and $(z,a)$.
The injection from $J$ into $J\sqcup\{\ast\}$ that sends $l$
to the new index and every other coordinate to its old index
restricts this equivalence to
$$
z'[l\leftarrow a']\sim_h z[l\leftarrow a].
$$
Freeness of $z_l$ gives $P(z[l\leftarrow a])=0$.
Transfer the vanishing through the last equivalence to $w$.
This is why the proof needs one extra index rather than simply
applying the old equivalence to arbitrary replacements.

The cardinality estimate `w361913` comes from the supplied
polynomial-closure-properties input with the second index set
empty: if $|J|\le h$, then
$|\mathcal P_h(J)|\le U(1,h)$.
This input supplies the finite test family used in the
following construction.

**Sections with maximal coordinate constraints.**
The lemma `v537254` in [P.M02556 136–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L136-L168)
starts with $S\subseteq K^{\sigma\sqcup\tau}$ invariant at $h$
and the inequality $|\sigma|+2|\tau|+2\le h$.
For $I\subseteq\tau$, define a set of triples by
$$
T_I=\{(y,b,p):(y,p)\in S,\ p_l=b_l\text{ for }l\in I\}.
$$
The retained coordinate indices inject into the full index set.
Precomposing a tuple with this injection drops its middle block.
The projection of tuples can identify distinct tuples.
The equalities $p_l=b_l$ are bounded tests, so $T_I$ is
invariant at $h$ by the preceding closure lemmas.
Its projection
$$
D_I=\{(y,b):\exists p,\ (y,b,p)\in T_I\}
$$
is invariant at $U(9,h)$.
The source constructs $G_I\subseteq T_I$ by adding two conditions:
every $b_l$ in $(y,b)$ is free at $U(9,h)$, and
$(y,b)\notin D_{I\cup\{l\}}$ for every $l\notin I$.
The second condition is maximality of the set of imposed
equalities for that fixed pair $(y,b)$.

All three conditions defining $G_I$ transfer under
equivalence at $U(18,h)$.
For the first condition weaken the tests to $h$.
For freeness use the just-proved freeness invariance at
$U(9,U(9,h))$, bounded by $U(18,h)$.
For the maximality conditions use the complement of each
projected set $D_{I\cup\{l\}}$, invariant at $U(9,h)$,
and restrict the full triple to its first two blocks.
These are the three components of the first conclusion of
the lemma, at lines 150–154.

Fix $(y,b,p)\in G_I$.
For every $l$, freeness and finiteness of the test family
give a finite exception set $E_l$ as above, at $U(9,h)$.
Consider any point $p'$ of the section
$$
A_I(y,b)=\{p':(y,p')\in S,\ p'_j=b_j\text{ for }j\in I\}.
$$
The source proves $p'_l\in E_l\cup\{b_l\}$ for every $l$.
Suppose instead that $p'_l\notin E_l\cup\{b_l\}$.
Then $l\notin I$.
Replace the middle value $b_l$ by $p'_l$, writing the
new middle tuple as $b'$.
Freeness outside the exception set gives
$(y,b)\sim_{U(9,h)}(y,b')$.
All equalities for indices in $I$ are still satisfied by $p'$,
since none of them uses the changed coordinate.
The extra equality at $l$ holds by construction.
Thus $(y,b')\in D_{I\cup\{l\}}$ with witness $p'$.
Invariance of this projection transfers membership back to
$(y,b)$, contradicting the defining maximality of $G_I$.
Therefore
$$
A_I(y,b)\subseteq\prod_{l\in\tau}(E_l\cup\{b_l\}).
$$
The product is finite. This proves the finite-section
conclusion without assuming that the original fibre of $S$
at $y$ is finite.

For the existence conclusion, suppose $y$ has a witness in $S$.
Use the bounded-natural-constants lemma at $U(9,h)$
on the pair $(y,b)$.
The cardinal bound on the tests is $U(1,U(9,h))=U(10,h)$,
so the selected constants satisfy
$b_l\le U(10,h)U(9,h)$.
Choose an inclusion-maximal $I$ among the finite subsets
of $\tau$ for which $D_I$ contains $(y,b)$.
The empty set is feasible because the fibre is nonempty.
A witness $p$ for the maximal set then belongs to $G_I$,
by the already established freeness and maximality.
This is the existence part at lines 164–168.

**Why the final free-coordinate contradiction uses the original section.**
Here $(\sigma,\tau)=(\iota,\pi)$ in the notation of the preceding argument.
The point-selection theorem starts by isolating the chosen minimal
prime with a nonzero polynomial $f$ of degree at most $D$.
At [P.M02556 79–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L79-L86), `v010477` writes
$f$ with coefficients indexed by the box
$\Lambda=\tau\to\operatorname{Fin}(D+1)$.
Every monomial in its support lies in this box since each
exponent is bounded by the total degree.
The map from the box into finitely supported exponents is
injective, and assigning the original coefficient to each
box entry (zero off the support) gives the identity
$$
f(p)=\sum_{w\in\Lambda}c_w\prod_jp_j^{w_j}.
$$
In lines 178–196 the coefficients are treated as variables.
The count $|\Lambda|\le(D+1)^s$ and the sum of exponents
at most $sD$ control the monomials
$C_w\prod_jX_j^{w_j}$ in the enlarged coordinate ring.
The polynomial-closure input bounds the entire sum at
$g=U(1,2(D+1)^s+sD+2s+2)$.
Consequently nonvanishing of the sum is an invariant
condition at $g$, and the finite-section construction applies
to the enlarged family.

The chosen section point has fixed original parameters
$\kappa$, fixed natural constants $b$, and a coefficient
tuple for $f$. In [P.M02556 201–218](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L201-L218)
the source projects a set with variables consisting of the
distinguished value $a$, the pair $(\kappa,b)$, the coefficient
array $c$, and a prospective point $p'$.
In lines 204–208 the retained indices inject into the larger index set.
Precomposition forgets $a$ and puts the retained coordinates in the order
$((\kappa,c),b,p')$ required by $G_I$.
The condition is membership in $G_I$ together with
$a=p'_l$.
Since $G_I$ is invariant at $U(18,g)$, this condition is
also invariant there, using the coordinate equality lemma.
Projection onto $(a,\kappa,b)$ is invariant at
$U(9,U(18,g))\le U(27,g)$.

Suppose the distinguished value $p_l$ were free at $U(27,g)$
in the tuple $(p_l,\kappa,b)$.
The finite exceptional set lemma would give the same
bounded tests for every replacement $a$ outside a finite set.
Projection invariance would therefore produce, for every
such $a$, some coefficient array $c'$ and point $p'$ with
$p'_l=a$ and $((\kappa,c'),b,p')\in G_I$.
The coefficient array is permitted to vary with $a$.
The point $p'$ lies in the fixed section
$$
A_I=\{x:(\kappa,x)\in S,\ x_j=b_j\text{ for }j\in I\}
$$
of the original family, and the polynomial given by $c'$
is nonzero at $p'$.
The finite-section conclusion for the enlarged family
says precisely that the part of $A_I$ on which that polynomial
is nonzero is finite.
By `v939934`, only finitely many points of $A_I$ can belong
to any finite principal open of $A_I$.
Their $l$-th coordinate values form a finite set.
This contradicts infinitude of $K$, because every $a$
outside the finite exception set was obtained in this way.
It is not sufficient to apply finiteness to a single
coefficient array: the Noetherian-ideal argument above
is needed for the union over the varying arrays.

Negate the freeness predicate. The witness is a size-$U(27,g)$
polynomial $P$ vanishing at $(p_l,\kappa,b)$, together with
a tuple differing only in the distinguished coordinate
at which $P$ does not vanish.
In lines 221–230 the polynomial substitution sends the
distinguished variable to $X_{\mathrm{none}}$,
the original parameter variables to $X_{\mathrm{some}(i)}$,
and the middle variables to constants $b_j$ in $k_0$.
Each integer $b_j$ is at most $U(10,g)U(9,g)$. The coefficient lemma
needs a strict inequality, so the proof uses the larger budget
$U(27,g)+U(10,g)U(9,g)+1$ (P.M99259 41 and P.M02556 225–228).
The polynomial-closure substitution bound gives the
new size $U(1,U(27,g)+U(10,g)U(9,g)+1)$.
Composition of evaluation with substitution preserves
both the vanishing at $(p_l,\kappa)$ and the nonvanishing
at the replacement distinguished value.
This yields the separating witness of the original
minimal-prime theorem.

See the [reading free-coordinate and finite-open lemmas](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L20-L59),
[monomial box and bounded constants](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L85-L127),
[projection and finite sections](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L130-L174),
and [point selection and substitution](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L179-L236).

#### Applying the finite sections to the chosen component

In lines 176–200 the proof writes $f$ using a bounded monomial array and treats its coefficients as extra parameters. Apply the bounded-section lemma [P.M02556 136–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L136-L168) to the enlarged family with the condition $f(p)\ne0$. With

$$
g=U(1,2(D+1)^s+sD+2s+2),
$$

it supplies an index subset $I$, natural constants $b_l\le U(10,g)U(9,g)$ and a point $p$ on the selected section. Its section in the enlarged fibre, where the coordinates indexed by $I$ equal $b_l$, is finite. The chosen point still satisfies $f(p)\ne0$, so the inclusion above applies.

For each $l$, lines 201–218 show that the distinguished value $p_l$ is not free for the bounded relations at $U(27,g)$ with the parameters $(\kappa,b)$ fixed. Here free means that every bounded polynomial vanishing at the tuple would continue to vanish after replacing that coordinate by any value. If it were free, all but finitely many replacements would have the same bounded relation tests, by P.M02556 19–35. The projected section condition transfers to these replacements. Each would then occur as the $l$-th coordinate of a point of the fixed section of the original fibre lying in some finite principal open of that section. By [P.M02556 43–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L43-L53), only finitely many such points exist, even though the witnessing principal open may vary. Indeed the polynomials with finite nonzero locus on a set form an ideal, and finitely many generators suffice by Noetherianity. This contradicts infinitude of $K$.

Negating freeness produces a bounded polynomial vanishing at $p_l$ but not at some other distinguished value. In lines 219–230 substitute the constants $b_l$ and keep the parameter variables and distinguished variable. The evaluation identity for this substitution preserves both witnesses. The polynomial-size bound becomes

$$
C(s)=U(1,U(27,g)+U(10,g)U(9,g)+1).
$$

The estimates in [P.M99382 9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99382.lean#L9-L23) give $C(s)\le\operatorname{ackIterate}(7,100^3,s)$. The intermediate indexed bound for $g$ is `Control 7 300 s`, the three subsequent bounds have indices $900,900,901$, and the final composition yields the stated common bound. The bound applies to the chosen point on each minimal prime. Other points of the fibre may have larger degree.

See the [reading proof](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L179-L236) and [growth assembly](../Edition/P/UniformPoints/G/GradeFunctionGrowthBounds.lean#L14-L28).

### Bounded coefficients for the generators of a general-type subfield

The output of [P.M89462 12–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89462.lean#L12-L32) (original `w352420`, reading `subfield_param_main`) is the predicate `BoundedSubfieldGenerators` in P.M16746 44–46. For a generic tuple $\xi$ of the parameter fibre, let $W$ be a general-type intermediate field contained in $K(\xi)$. The conclusion represents $W$ by at most $N+1$ ratios of evaluations of polynomials over $K$, with a common denominator nonzero at $\xi$. It bounds not only the degrees of those polynomials but the algebraic descriptions of their coefficients over the original parameters $\kappa$.

The proof first applies [P.M87057 74–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L74-L90) (original `v040221`) to replace the ambient field by $K(\xi)$. The same evaluations, regarded in this smaller field, have exactly the original vanishing relations. The restriction of $W$ is isomorphic to $W$ over $K$, so the base-change input transfers its general-type property. The resulting generators lift back along the inclusion into the original ambient field. The remainder of the assembly therefore works with $K(\xi)=L$.

The parameterization lemma P.M87057 178–241 (original `v537254`) supplies finite sets of monomials $V,\tau$, a number $d\le N$, and a coefficient tuple $p_0$. The ratios represented by $p_0$ generate $W$. For any coefficient tuple $p$ in the same bounded polynomial-equivalence class as $p_0$ with $\kappa$ fixed, the lemma supplies a nonzero common denominator, a nonzero defining relation with the distinguished-variable degree bound, and independent coordinates indexed by `some`. The assembly uses the budgets

$$
b=\operatorname{ackIterate}(7,12,s),\qquad
u=U(27,b),\qquad
B=\operatorname{ackIterate}(7,100^4,s).
$$

The combined parameter count and both monomial degree bounds are at most $b$. In lines 21–24 the source uses the indexed `Control` arithmetic to show $b\le B$, $C(u)\le B$, and $2\le B$, where $C$ is the bounding function supplied by the minimal-prime input (P.M16746, original `w681509`). No monotonicity of $C$ is needed.

In lines 25–29, choose a minimal prime $q$ of the vanishing ideal of the bounded equivalence class in the coefficient variables such that $p_0$ lies in its zero locus. This zero locus is irreducible by P.M87057 67–72. The minimal-prime input gives another tuple $p$ in the class, with $q\subseteq I(p)$, and with every coordinate of $p$ satisfying `BoundedAlgebraicOver` at $C(u)$. Thus $p$ and $p_0$ both lie in the chosen irreducible zero locus. The admissibility and defining-relation lemmas verify the hypotheses of `ConstancyOfGeneralTypeSubfields` on this locus. The ratios for $p$ still generate $W$. Thus the replacement bounds the coefficients while preserving the subfield itself.

Finally [P.M87057 40–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L40-L65) converts the coefficient arrays into actual polynomials. For an array $c$ indexed by $V$, the polynomial is

$$
A_c(X)=\sum_{\alpha\in V}c_\alpha X^\alpha.
$$

Its evaluation is exactly the linear combination of the monomial values at $\xi$ used in the ratio presentation. Its total degree is at most the monomial degree bound, and its coefficients are the given entries on $V$ and zero outside $V$. The lemma `fin` uses an embedding $\operatorname{Option}(\operatorname{Fin}d)\hookrightarrow\operatorname{Fin}(N+1)$ and a surjective inverse function to repeat numerator indices if necessary, without changing the range of the ratios. The denominator index remains `none` in the outer option. This preserves its nonvanishing.

In P.M89462 30–32 the coefficient predicate is instantiated at $B$. For zero coefficients the source uses the polynomial $X_{\mathrm{none}}$, which takes the value zero at zero and one at one. For the other coefficients the proof enlarges their supplied algebraic bound from $C(u)$ to $B$. Hence all coefficients, including those absent from the support, satisfy the required predicate. The field equality from the irreducible family is composed with the equality from `fin` to finish the assembly. See the [reading assembly](../Edition/P/UniformPoints/S/SubfieldParametrizationAssembly.lean#L18-L38) and [coefficient conversion and field restriction](../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L46-L96).


### How coefficient replacement bounds the relation degree from below

The parameterization step cited above is [P.M87057 178–241](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L178-L241), original `v537254`, reading `normalize_with_positions`. The argument requires an algebraically closed field $K$ over $\overline{\mathbb Q}$, a compatible extension $L/K$, a tuple $\xi$ generic for the fibre at $\kappa$ in the sense of the full polynomial-vanishing equivalence over $K$, and $K(\xi)=L$. The size hypothesis is $|\iota|+N\le g$, and the number $d$ of independent ratios is at most $N$. The earlier bounded-rational-basis and minimal-relation inputs give ratios generating the general-type subfield and bounded defining relations for algebraically dependent tuples with an independent subtuple.

#### From finite rational fibres to the bound on a principal relation

The minimal-relation input of the coefficient parameterization controls
the distinguished-variable degree and the total degree separately.
The auxiliary proof in P.M13486 first identifies a prime relation
with a minimal polynomial over a fraction field, then bounds field
degrees using isolated points of rational-map fibres.
The numerical bound on isolated points is an input of lines 50–51;
finiteness of a single fibre does not imply this uniform bound.

**Prime relations and minimal polynomials.**
In [P.M13486 7–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L7-L31), take an algebraically independent
tuple $v:\tau\to L$ over $k$, with $\tau$ finite, and $a\in L$.
Write $A=k[X_i:i\in\tau]$ and $E=k(v)$.
The equivalence `optionEquivLeft` views a polynomial $G$
on the option indices as a univariate polynomial $G^*(Y)$ over $A$,
with $Y$ corresponding to `none`.
The evaluation identity `opt` is
$$
G(a,v)=G^*(Y)\big|_{X_i=v_i,\;Y=a}.
$$
Polynomial induction treats constants, addition, and multiplication
by a variable, distinguishing the two option cases.
Algebraic independence makes the coefficient evaluation $A\to E$
injective; every element of $E$ is a quotient of two evaluations
of polynomials in $A$. This supplies the fraction-ring structure.
The algebra map into $E$ followed by its inclusion into $L$
is evaluation at $v$. Consequently mapping $G^*$ to $E[Y]$
and evaluating at $a$ agrees with evaluating $G$ at $(a,v)$.

Suppose $R$ is prime in the combined polynomial ring and
$R(a,v)=0$. The polynomial $R^*$ is irreducible in $A[Y]$.
If it had degree zero in $Y$, its constant coefficient
would vanish at $v$, so independence would make that coefficient
zero, contrary to irreducibility.
The primitive-polynomial criterion gives primitivity of $R^*$.
The fraction-field irreducibility criterion then gives
irreducibility of its image $\widetilde R\in E[Y]$.
As $\widetilde R(a)=0$, its monic normalization is
$$
m_{a,E}=\operatorname{lc}(\widetilde R)^{-1}\widetilde R.
$$
Multiplication by this nonzero scalar preserves the degree.
The injective coefficient map preserves degree, and the option
equivalence identifies the degree in $Y$ with $\deg_{\mathrm{none}}R$.
For a polynomial $G$ with $G(a,v)=0$, the minimal polynomial
divides the image of $G^*$ in $E[Y]$.
The normalization identity yields divisibility by $\widetilde R$.
Primitivity descends this divisibility to $A[Y]$, and the
option equivalence transports it back to $R\mid G$.
These are the two conclusions of `v780494`.
Since $R$ vanishes itself, the divisibility assertion implies
that the full kernel is generated by $R$.
The proof does not start by assuming that the full kernel is principal.

**Transferring a relation between rational tuples.**
In [P.M13486 32–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L32-L48), take $\xi:\iota\to L$
and $x:\iota\to M$ with $I_k(\xi)\subseteq I_k(x)$.
For finite $\tau$ let $p_i,q_i\in k[X_\iota]$ satisfy
$q_i(x)\ne0$ for all $i\in\tau$.
The kernel inclusion implies $q_i(\xi)\ne0$.
Write $r_i(t)=p_i(t)/q_i(t)$ for $t=\xi,x$.
The induction in `w029846` chooses $H,S\in k[X_\iota]$
for each polynomial $G$ in the ratio variables such that
$$
S(x)\ne0,\qquad H(t)=S(t)G(r(t))\quad(t=\xi,x).
$$
The pair is chosen simultaneously for both tuples.
For a constant $c$ choose $(H,S)=(c,1)$.
For the sum of two polynomials represented by $(H,S)$
and $(H',S')$, use
$$
(HS'+H'S,\;SS').
$$
For multiplication by $X_i$ use $(Hp_i,Sq_i)$.
The denominators remain nonzero at $x$.
The addition identities follow by distribution;
the multiplication identities use nonvanishing at both tuples.
If $G(r(\xi))=0$, then $H(\xi)=0$, and kernel inclusion
gives $H(x)=0$. The identity at $x$ and $S(x)\ne0$
give $G(r(x))=0$.
This relation transfer does not require a field embedding between
the fields generated by the two tuples.

**Finiteness of the rational fibre.**
In [P.M13486 49–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L49-L68), take $k$ algebraically
closed, finite $\iota$, and a system $T\subseteq k[X_\iota]$.
The full generic-point condition is
$$
P(\xi)=0\quad\Longleftrightarrow\quad
P(t)=0\text{ for every }t\in V_k(T).
$$
Assume $L$ is algebraic over the $k$-subalgebra generated by
$r_i(\xi)$, and take an algebraically independent tuple
$y:\tau\to M$ over $k$.
The fibre of `w308860` consists of the tuples $x$ satisfying
$$
A(x)=0\ (A\in T),\qquad
p_i(x)=y_iq_i(x),\qquad q_i(x)\ne0\ (i\in\tau).
$$
For each $j\in\iota$ choose a nonzero option-variable polynomial
$G_j$ with
$$
G_j(\xi_j,r(\xi))=0.
$$
If there were no such relation, the option tuple would be
algebraically independent. The option independence criterion
would make $\xi_j$ transcendental over the algebra generated
by the ratios, contrary to the assumed algebraicity of $L$.
Apply the option equivalence to $G_j$ and map its coefficients
by evaluation at $y$, obtaining $g_j(Y)\in M[Y]$.
It is nonzero: the option equivalence is injective, as is
the coefficient evaluation by independence of $y$.

At a point $x$ of the fibre the prime evaluation kernel
contains the ideal generated by $T$, hence its radical.
By genericity and the Nullstellensatz over $k$,
every polynomial vanishing at $\xi$ is in that radical.
This proves $I_k(\xi)\subseteq I_k(x)$ even though $x$
takes values in the extension field $M$.
Apply the relation-transfer lemma with the option tuple
whose distinguished numerator is $X_j$ and denominator is $1$;
the other numerators and denominators are $p_i,q_i$.
The fibre equations and nonvanishing give
$$
G_j(x_j,r(x))=G_j(x_j,y)=g_j(x_j)=0.
$$
Consequently every point of the fibre lies in the product
of the finite root sets of the nonzero univariate polynomials
$g_j$, over the finite coordinate set $\iota$.
The fibre is finite. No numerical uniform count is yet obtained.

**Separating a point of a finite set.**
In [P.M13486 70–78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L70-L78), let $Y\subseteq M^\iota$
be finite and $x$ be any point.
For $y=x$ choose the constant polynomial $1$.
For $y\ne x$ choose $j$ with $x_j\ne y_j$, and use $X_j-y_j$.
The polynomial selected for each $y$ is nonzero at $x$,
and for $y\ne x$ it vanishes at $y$.
Taking their product produces a polynomial $l$ satisfying
$$
l(x)\ne0,\qquad
y\in Y,\ l(y)\ne0\ \Longrightarrow\ y=x.
$$
This is `w454632`. There is no degree restriction on $l$.
Given a degree bound on the equations, the isolated-point input bounds
the number of isolated points. The separating polynomial can have any degree.

**Counting the embeddings of a finite extension.**
In [P.M13486 80–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L80-L107), take a tower
$k\to E\to L$ of characteristic zero with $k$ algebraically closed, $[L:E]<\infty$
and $E(\xi)=L$. Let $u_i\in E$ be algebraically independent
over $k$ with images in $L$ equal to $p_i(\xi)/q_i(\xi)$,
and all $q_i(\xi)\ne0$.
Keep both index sets finite and retain the full generic-point equivalence
for $\xi$ and $T$ above. Also retain algebraicity over the algebra generated
by the ratios.
Assume $p_i,q_i$ and the equations in $T$ all have degree
at most $c$.
The input `iso` bounds by $B$ the number of points of
any such degree-$c$ zero locus over an algebraically closed
field of characteristic zero that admit a separating polynomial
in the full zero locus. The conclusion of `w361913`
is $[L:E]\le B$.

Choose an algebraic closure $\Omega$ of $E$.
The images $y_i$ of the $u_i$ there remain independent.
Consider over $\Omega$ the equations
$$
T'=\operatorname{map}_{k\to\Omega}(T)
\cup\{\,p_i^\Omega-y_iq_i^\Omega:i\in\tau\,\}.
$$
The support of a polynomial cannot grow under coefficient
mapping. Multiplication by a scalar cannot increase degree,
and the degree of a difference is bounded by the maximum
of the two degrees.
Thus each equation of $T'$ has degree at most $c$.
The part $Y$ of its zero locus with all denominators nonzero
is finite by `w308860`.

Every $E$-embedding $\phi:L\to\Omega$ gives a tuple
$x=\phi\circ\xi$ in $Y$.
For the original equations use genericity to obtain
$A(\xi)=0$ for $A\in T$, and apply $\phi$.
The added equations follow from the ratio identities:
$$
\phi(p_i(\xi))=y_i\phi(q_i(\xi)).
$$
Here $\phi$ fixes $E$, and injectivity preserves nonvanishing
of $q_i(\xi)$. Different embeddings give different tuples,
since agreement on the tuple and on $E$ implies agreement
on the whole field generated by them.

For $x=\phi\circ\xi$, choose a separating polynomial $l$
for the finite set $Y$. To isolate $x$ in the full zero locus
of $T'$ the proof multiplies by the denominator product:
$$
f=\left(\prod_i q_i^\Omega\right)l.
$$
The value $f(x)$ is nonzero. At any $z\in V_\Omega(T')$,
nonvanishing of $f(z)$ implies that all denominators are nonzero,
so $z\in Y$, and then $l(z)\ne0$ forces $z=x$.
This does not insert an additional equation into $T'$,
so the degree bound on its equations remains $c$.
The map $\phi\mapsto\phi\circ\xi$ injects the embeddings
into the isolated points counted by `iso`.
In characteristic zero finite extensions are separable, hence
$$
[L:E]=|\operatorname{Hom}_E(L,\Omega)|\le B.
$$

**A minimal-polynomial bound for any bounded basis.**
In [P.M13486 109–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L109-L119), assume $k(\xi)=L$.
Take a finite transcendence basis $v$ of $L/k$ given by ratios
at $\xi$, with numerators and denominators of degree at most
$c$ and nonzero denominator values.
For $E=k(v)$, $L/E$ is algebraic by the basis property.
The finite family $\xi$ generates $L$ over $E$, so $L/E$
is finite. The elements of the basis, regarded as a tuple in
$E$, remain independent over $k$ and map to the required ratios.
The previous lemma gives $[L:E]\le B$.
For any $a\in L$, the usual degree bound on its minimal
polynomial gives
$$
\deg m_{a,E}\le[L:E]\le B.
$$
This is `v957260`. The basis can include ratios, not only
coordinates of the original tuple.

**Bounding each variable degree of the same relation.**
The theorem [P.M13486 120–152](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L120-L152) takes a
dependent tuple $w:\operatorname{Option}(\sigma)\to L$
whose `some` coordinates are independent.
Keep the algebraically closed base of characteristic zero, the generic-point
equivalence for $\xi$, the hypothesis $L=k(\xi)$ and the finite index sets.
Each entry is a ratio at $\xi$ of two polynomials of degree at most $c$, with
denominator nonzero at $\xi$ and $c\ge1$.
The evaluation kernel is a nonzero prime ideal.
The prime-element existence theorem used at line 124 gives
a prime polynomial $R$ belonging to that ideal.
Apply `v780494` with $a=w_{\mathrm{none}}$ and
$v=w\circ\mathrm{some}$ to obtain
$$
I_k(w)=(R),\qquad
\deg_{\mathrm{none}}R
=\deg m_{w_{\mathrm{none}},\,k(w\circ\mathrm{some})}.
$$
The remaining task is to bound total degree, not just the
degree in the distinguished variable.

Fix any index $o$ of the option set.
If $\deg_o R=0$, its bound by $B$ is immediate.
If $\deg_o R>0$, the family $(w_j)_{j\ne o}$ is independent.
Indeed, a nonzero relation on this family would rename to
a nonzero relation $G$ on the entire tuple with $o$ absent
from its variables. The principal-kernel assertion gives
$G=RQ$ with $Q\ne0$.
Individual variable degrees add for a nonzero product, yielding
$$
0=\deg_oG=\deg_oR+\deg_oQ>0,
$$
which is impossible.

Extend the independent family of other coordinates to a
transcendence basis $S$ inside its union with $\xi$;
that union is algebraically generating because $\xi$ generates $L$.
The source chooses $S$ as a finite set containing the other
coordinates and contained in the union.
For each basis entry from $w$, use its given ratio representation;
for each entry $\xi_j$, use $X_j/1$, of degree at most $c$
by the assumption $1\le c$.

There is an injection from the old option-variable set
to $\operatorname{Option}(S)$ sending $o$ to `none`
and every other $j$ to its value $w_j$ in the `some` part.
The latter assignment is injective by independence.
The extended tuple with distinguished entry $w_o$ and remaining
entries $S$ restricts along this injection to the old tuple.
Rename $R$ along the injection. Primality is preserved by
the prime-renaming criterion, and the evaluation identity
for renaming shows that the renamed polynomial vanishes on
the extended tuple. Injectivity preserves the individual
degree, so its degree in `none` equals $\deg_oR$.
Apply `v780494` with $S$ and $w_o$.
The result, followed by `v957260`, gives
$$
\deg_oR=\deg m_{w_o,k(S)}\le B.
$$
This bounds the variable degree of the original $R$ itself;
no different relation is chosen for the different indices.

Finally $|\sigma|\le\operatorname{trdeg}_kL\le|\iota|$,
by independence of the original subtuple and generation by $\xi$.
Each monomial in the support of $R$ has exponent at most
$\deg_oR$ in the variable indexed by $o$.
Summing the individual bounds over the option indices gives
$$
\deg R\le (|\sigma|+1)B\le (|\iota|+1)B.
$$
This is the total-degree bound of `v044035`, alongside the
kernel and distinguished-degree equalities.
The factor counting variables is distinct from the numerical
isolated-point input $B$.

The [application to a shared denominator](../Edition/P/UniformPoints/I/IsomorphismDrivenDegreeBound.lean#L12-L21)
in P.M12507 6–15 uses $N$ variables and the degree bound $c+1$. With
$B=(c+2)^N$ the resulting total-degree bound is $D=(N+1)(c+2)^N$.
If the common denominator vanishes at $\xi$, all the ratios are zero
by Lean's convention for division by zero. The proof then represents
each value by $0/1$ to meet the nonvanishing hypothesis.

See the [reading prime relation and transfer proof](../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L13-L54),
[finite fibre and separation](../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L55-L84),
[embedding count and minimal-polynomial bound](../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L86-L125),
and [principal-relation bound](../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L126-L158).

#### Applying the bounded-relation input to coefficient replacement

**Adjoining the same generic coordinates (lines 124–147).** First, specializing the parameter variables of the equations $T$ at $\kappa$ gives polynomials in the fibre coordinates with total degree at most the original bound (original `v036057`). Write $\sim_h$ for agreement on vanishing of every polynomial over $\overline{\mathbb Q}$ satisfying `productCoeff h`. Under its variable-count and size hypotheses, `equiv_append_generic_point` (original `w124429`) proves

$$
(\kappa,p)\sim_{U(9,g)}(\kappa,p')
\quad\Longrightarrow\quad
(\kappa,p,\xi)\sim_g(\kappa,p',\xi).
$$

In one direction the equivalence-extension input gives a tuple $x$ over $K$ for the second parameter array, such that the joint arrays with $\xi$ and $x$ agree at size $g$. The renamed equations of $T$ vanish at $(\kappa,\xi)$ by genericity and therefore vanish at $(\kappa,x)$. For a size-$g$ polynomial vanishing at $(\kappa,p',\xi)$, first specialize its parameter and coefficient variables at $(\kappa,p')$. Genericity over $K$ says that this specialized polynomial vanishes at every point of the fibre, in particular at $x$. The equivalence on the joint arrays transfers that relation back to $(\kappa,p,\xi)$. Exchange $p,p'$ for the converse. This step does not assert that the two full relation ideals are equal.

**Clearing denominators within the size bound (lines 150–176).** For a coefficient array $p$, define $a_o(p,\xi)=\sum_{\ell\in V}p_{o,\ell}\xi^\ell$. The denominator is $a_{\mathrm{none}}$ and the ratios are $w_i=a_{\mathrm{some}(i)}/a_{\mathrm{none}}$. In the application $\sigma=\operatorname{Option}(\operatorname{Fin}(d))$. The outer `none` labels the common denominator. The numerator for the distinguished ratio is indexed by `some(none)`. Let $R_p$ be the polynomial with coefficients given by the second block of $p$ and monomial index set $\tau$. Suppose both monomial degree bounds are at most $D$, and the total variable and auxiliary index counts satisfy the inequality at line 151. The polynomial-representation lemmas of P.M87057 20–34 give a representation of each $a_o$ at size $U(4,g)$ and of the expression

$$
H(p,\xi)=\sum_{\gamma\in\tau}p_\gamma
\left(\prod_i a_{\mathrm{some}(i)}^{\gamma_i}\right)
a_{\mathrm{none}}^{D-\sum_i\gamma_i}
$$

at size $U(9,g)$. The exponent in the last factor is nonnegative by the monomial degree bound. If $a_{\mathrm{none}}\ne0$, this is exactly $a_{\mathrm{none}}^D R_p(w)$. Therefore, by applying the preceding joint-array lemma at size $U(9,g)$, agreement of the parameter arrays at size $U(18,g)$ transfers nonvanishing of the denominator and vanishing of the relation. It also transfers nonvanishing of $R_p$. If every new coefficient in $\tau$ were zero, the corresponding coordinate-polynomial tests would force every old coefficient to be zero. This is the three-part conclusion of `v159054` (reading `transfer_ratio_relation`).

**Detecting independence by the distinguished-variable degree (lines 91–120).** If a dependent tuple has principal evaluation kernel generated by $R$, then $R\ne0$ and $R$ vanishes at the tuple (`nz`). If the coordinates indexed by `some` are independent, the degree of $R$ in the distinguished coordinate `none` is positive (`v585129`). Otherwise the polynomial could be renamed from the independent coordinates alone. Conversely, `independent_and_degree_ge_of_relation_bounds` (original `v777704`) assumes that the whole tuple is dependent and every nonzero vanishing polynomial of degree at most $D$ has distinguished-variable degree at least a positive integer $e$. Its additional input provides a principal relation of total degree at most $D$ for each dependent reindexing $w\circ f$ whose `some` coordinates are independent, where $f:\operatorname{Option}(\operatorname{Fin}(m))\to\operatorname{Option}(\operatorname{Fin}(d))$ is arbitrary, with the distinguished-variable degree equal to the source's minimal-relation degree. To prove independence of the original `some` coordinates, induct on the length of an injectively chosen subfamily. At the first dependent subfamily the input supplies a relation. Rename its variables injectively into the original `some` indices. This relation is nonzero, vanishes, and has degree at most $D$, but has distinguished-variable degree zero. This contradicts $e>0$. Finally apply the input to the whole tuple to bound its minimal-relation degree below by $e$.

**Putting the bounds together (lines 185–241).** For the original rational generators the source takes

$$
c=(g+2)^{2^{N+16}},\qquad D=(N+1)(c+2)^N.
$$

The monomial sets for the numerators and denominator lie in the degree-$c$ box $V$, and a principal relation $R$ has total degree at most $D$. The proof bounds $c,D$ and the cardinalities of the monomial boxes by $y=\operatorname{ackIterate}(7,9,g)$ using the indexed growth estimates. The larger budget $G=\operatorname{ackIterate}(7,12,g)$ accommodates the coefficient arrays and an additional relation support of cardinality at most $y$. The original coefficient array $p_0$ consists of the ratio-polynomial coefficients in $V$ and the coefficients in $\operatorname{supp}R$. It realizes exactly the original ratios and the relation $R$.

The transfer lemma now uses $G$ as its budget and $y$ as its clearing exponent (line 209). The cutoff for the test relations $Q$ remains $D$.

Take $p'$ with $(\kappa,p_0)\sim_{U(27,G)}(\kappa,p')$. The transfer lemma first gives the new nonzero denominator and new nonzero vanishing relation. Set $e=\deg_{\mathrm{none}}R>0$. To use the independence criterion, consider any nonzero polynomial $Q$ of total degree at most $D$ vanishing at the new ratios. Extend the bounded equivalence to the coefficients of $Q$ (lines 233–237), obtaining coefficients on the same monomial index set $\operatorname{supp}Q$ for a polynomial $Q_0$ at the original ratios. The preceding transfer lemma ensures that $Q_0\ne0$ and that it vanishes there. Its distinguished-variable degree is at most that of $Q$, since no monomial outside $\operatorname{supp}Q$ was introduced. The original evaluation kernel is the principal ideal $(R)$, so $Q_0=RH$ for some nonzero $H$. Additivity of the degree in the distinguished variable gives

$$
e=\deg_{\mathrm{none}}R\le\deg_{\mathrm{none}}Q_0
\le\deg_{\mathrm{none}}Q.
$$

The criterion now gives independence of the new `some` coordinates and the required lower bound on the minimal-relation degree of the new whole tuple. The universal relation polynomial built from $\operatorname{supp}R$ has distinguished-variable degree at most $e$. Thus it satisfies the degree condition used by the subsequent constancy theorem. No equality of full kernels for the coefficient arrays or of their specialized relation polynomials is needed. Compare the [reading independence and transfer lemmas](../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L97-L182) and the [parameterization assembly](../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L184-L247).

### The valuation-intersection description of the graded section spaces

The graded-section criterion requires the exact valuation description w867926, stated in [P.M61470 57–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L57-L58) and proved by w993186 in [P.M23314 9–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L9-L67).
Let $K/k$ be finitely generated in characteristic zero, with finite transcendence basis $z$ and dual frame $D$. Equip $M=K(y)$ with the frame $E$ dual to $(y,\iota z)$ ([P.M32657 11–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L11-L14), [P.M61470 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L39-L41)).
Let $R_a$ be the weighted section submodule for $D,\mu$.
The submodule $W_c=v844034(D,\mu,y,c)$ is the span over $k$ of the monomials $\iota(h)y^a$ with $a\le c$ and $h\in R_a$.
Here $\iota:K\to M$ is the coefficient embedding.
The result constructs a family $\mathcal V$ of relative discrete valuation rings and a distinguished relative discrete valuation ring $I$ with uniformizer $y^{-1}$.
Each ring in $\mathcal V\cup\{I\}$ has the degree-one determinant bound
$$
v_O(g)\le v_O(y^{-2})
\quad\text{if }w588642(E,O,1,g,1).
$$
The claimed membership equivalence is
$$
f\in W_c\quad\Longleftrightarrow\quad
(\forall O\in\mathcal V,\ f\in O)
\ \land\ v_I(f)\le v_I(y)^c .
$$
The weight $\mu$ can take the value zero in this theorem.
The proof handles that case separately in constructing the Gauss valuation at a coefficient-field place.
The family of rings need not be finite.
The proof first establishes the weighted Gauss valuation and derivative estimates in P.M06717, then uses them to recover every coefficient of a polynomial.

#### The weighted value of a polynomial

Start with a valuation $V$ on $K$ with values in a linearly ordered commutative group with zero $\Gamma$ and a parameter $t\in\Gamma$.
In [P.M06717 10–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L10-L23), w902116 defines
$$
G_t(p)=\sup_{a\in\operatorname{supp}p} V(p_a)t^a
$$
for a polynomial $p=\sum_a p_a T^a$.
Here the supremum is over the finite support, with empty supremum zero.
Every coefficient term is bounded by $G_t(p)$.
For an index in the support this is the finite-supremum inequality.
For an index outside the support the coefficient is zero, so the term is zero.
Conversely, a common upper bound on all coefficient terms bounds $G_t(p)$.
Applying both inequalities to a monomial $cT^a$ gives $G_t(cT^a)=V(c)t^a$.
The lower bound comes from the coefficient at $a$.
The upper bound uses the fact that every other coefficient is zero.
This includes $c=0$ and gives $G_t(0)=0$.

For $t>0$ and $p\ne0$, the lemma top in [P.M06717 24–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L24-L30) proves that $G_t(p)>0$.
Indeed the leading coefficient is nonzero and its weighted value is positive.
Among the indices whose terms attain the finite supremum choose the largest index $i$.
The set of such indices in the support is nonempty by attainment of the finite supremum.
For any $a>i$ the term at $a$ is strictly below $G_t(p)$.
If equality held, positivity of the supremum would force $p_a\ne0$.
Thus $a$ would be another index in the filtered support attaining the maximum, contrary to maximality of $i$.
This choice of the *largest* maximizing index is what prevents cancellation in a particular coefficient of the product.

For $a+b=n$, the lemma term (lines 31–33) rewrites a term of the convolution as
$$
V(p_aq_b)t^n=(V(p_a)t^a)(V(q_b)t^b).
$$
The coefficient of $T^n$ in $pq$ is the sum of $p_aq_b$ over the finite antidiagonal $a+b=n$.
By the valuation inequality for sums and positivity of $t^n$, its weighted value is at most $G_t(p)G_t(q)$.
The common-upper-bound property then proves $G_t(pq)\le G_t(p)G_t(q)$.
This direction does not need a maximizing pair of coefficients.

For the reverse inequality in [P.M06717 38–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L38-L59), the zero-polynomial cases are discharged first.
Choose the largest maximizing indices $i$ for $p$ and $j$ for $q$.
At degree $i+j$ the pair $(i,j)$ contributes weighted value $G_t(p)G_t(q)>0$.
Every other pair $(a,b)$ with $a+b=i+j$ has either $a>i$ or $b>j$.
If $a>i$, the strict bound for the $p$ term combines with the upper bound for the $q$ term and positivity of $G_t(q)$.
If $a\le i$, then $b>j$ unless $(a,b)=(i,j)$; use the strict bound for the $q$ term and positivity of $G_t(p)$.
Thus each other summand has strictly smaller weighted value than the selected summand.
Since $t^{i+j}>0$, the unweighted coefficient terms have the same strict comparison.
The sum of the other terms has value strictly smaller than that of $p_iq_j$ by the strict finite-sum inequality.
The valuation of the sum of a larger term and a strictly smaller term equals that of the larger term.
It follows that the coefficient of $pq$ at $i+j$ has weighted value $G_t(p)G_t(q)$.
In particular $G_t(pq)$ is at least this value.
Together the two inequalities give multiplicativity.
The additive valuation inequality follows coefficientwise from $V(p_a+q_a)\le\max(V(p_a),V(q_a))$.
The monomial formula at $1$ and the zero formula supply the other valuation axioms.
This constructs w991681 in lines 34–64, under precisely the positivity assumption on $t$.

#### Extension to the rational-function field and integrality at finite places

The predicate w413139 in [P.M06717 68–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L68-L83) means that every evaluated monomial of a polynomial has valuation at most that of the entire polynomial.
It is stated for $W:M\to\mathbb Z^{\mathrm m0}$ and the chosen generator $y$.
In this ordered multiplicative group with zero, $\exp(m)$ is the nonzero element with integer logarithm $m$.
In particular $\exp(0)=1$ and multiplication adds integer exponents.
Zero is not $\exp(m)$ for any integer $m$.

When $y$ is transcendental over $K$ and $K(y)=M$, polynomial evaluation at $y$ is injective.
Use the evaluation homomorphism to make $M$ an algebra over $K[T]$.
The simple-adjunction characterization expresses every element of $M$ as a quotient of polynomial evaluations.
This is exactly the fraction-ring structure established by w348245.
It identifies the polynomial algebra map with evaluation, rather than with a separately chosen isomorphism.
For a valuation $V$ of $K$ with values in $\mathbb Z^{\mathrm m0}$ and an integer $\tau$, take $t=\exp(\tau)$ in the polynomial construction.
The nonzero elements of $K[T]$ have positive weighted value by top, so their values are not zero.
The condition for extending the valuation to the localization at nonzero divisors therefore holds.
Using the fraction-ring structure gives a valuation $W$ on $M$.
On polynomial evaluations its value is the weighted supremum.
In particular
$$
W(\iota(c)y^a)=V(c)\exp(\tau)^a .
$$
The coefficient upper bound gives w413139 for this $W$.
This is the extension theorem w290733; the integer $\tau$ can be negative, zero or positive.

A separate integrality statement v185148 in [P.M06717 84–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L84-L91) concerns arbitrary valuations $W$ on $M$ with values in $\mathbb Z^{\mathrm m0}$, not just the constructed Gauss valuations.
Suppose an element $f$ has value at most one for every such $W$ satisfying the following three conditions:
some element has value $\exp(-1)$;
every polynomial evaluation has value at most one;
and every $x$ with $W(x)\le1$ has an expression $x\,q(y)=p(y)$ with $W(q(y))=1$.
Then $f$ is a polynomial evaluation.
To prove this use the same fraction-ring structure over $K[T]$.
The height-one prime valuation of this Dedekind domain has an element of value $\exp(-1)$ and is at most one on its polynomials.
Every element in its valuation ring can be multiplied by a denominator from the complement of the prime to lie in $K[T]$.
That denominator has valuation exactly one.
Thus the assumed bound on $f$ applies to each height-one prime valuation.
The Dedekind-domain intersection theorem gives membership of $f$ in the image of $K[T]$.
This proves the stated conclusion without requiring the test valuations to be listed explicitly.

The normalized-value facts in [P.M06717 93–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L93-L106) will allow use of the local differential theorem with these valuations.
If $W$ takes the value $\exp(-1)$, it is nontrivial and its valuation subring is discrete.
For every $\gamma<1$ in $\mathbb Z^{\mathrm m0}$ one has $\gamma\le\exp(-1)$.
For zero this follows from the order bottom.
For nonzero $\gamma$ write it as $\exp(m)$; the strict inequality gives the integer inequality $m<0$, hence $m\le-1$.
Conversely a discrete valuation subring $P$ of $K$ has a normalized valuation $v$ into this group.
The source obtains it from the maximal ideal of the DVR and its height-one-prime valuation.
It has a uniformizing element with value $\exp(-1)$.
Its valuation ring is $P$: membership in $P$ gives a value at most one, and the lifting statement for the DVR gives the reverse implication.
Equivalence of the valuations follows from agreement of their at-most-one conditions.
This equivalence, rather than a chosen identification of their value groups, is used in the later comparisons.

#### From monomial differential bounds to bounds on arbitrary rational functions

The next lemmas in [P.M06717 109–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L109-L126) fix a derivation $\delta$ of $M/k$ and a valuation $W$ satisfying monomial dominance w413139.
To prove a property of all nonzero rational functions it is enough to prove it for nonzero polynomial evaluations and to show closure under quotients of nonzero elements.
Indeed $K(y)=M$ gives such a quotient representation and nonzero quotient implies both numerator and denominator are nonzero.
This is the reduction v777704.
The logarithmic derivative quotient identity
$$
\frac{\delta(a/b)}{a/b}=\frac{\delta(a)}a-\frac{\delta(b)}b
$$
holds for nonzero $a,b$ by Leibniz for division and cancellation of denominators.
The evaluation formula v751435 writes every polynomial evaluation as the sum of its evaluated monomials over its support.

Assume $W(\delta m)\le W(m)$ for every monomial $m=\iota(c)y^a$.
For a nonzero polynomial evaluation $p(y)$, apply $\delta$ to its finite support sum.
The valuation of each differentiated monomial is bounded by its original value, and then by $W(p(y))$ by monomial dominance.
The valuation sum inequality therefore bounds $W(\delta(p(y)))$ by $W(p(y))$.
Equivalently the logarithmic derivative has value at most one.
This latter property is stable under nonzero quotients by the quotient identity and the valuation inequality for subtraction.
The reduction v777704 extends it to every nonzero rational function.
Multiplying by its positive valuation gives $W(\delta f)\le W(f)$.
The zero case is immediate from additivity.
This proves v925712.

There is a stronger version strict in [P.M06717 127–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L127-L153).
Assume that for every nonzero monomial $m$,
$$
W\left(\delta(m)/m+\log W(m)\right)<1.
$$
Integer logarithms here are cast into $M$ inside the sum.
Every such integer has value at most one.
For a nonzero polynomial evaluation $f$, let $z=\log W(f)$.
The numerator of its corrected logarithmic derivative is $\delta(f)+zf$.
For a nonzero monomial $m$ in its expansion, write the corresponding numerator term as
$$
\delta(m)+zm
=(\delta(m)/m+\log W(m))m
 +(z-\log W(m))m .
$$
The first term has value strictly below $W(m)$ by the strict hypothesis and positivity of $W(m)$.
It is therefore strictly below $W(f)$.
For the second term there are two cases.
If $W(m)=W(f)$, their integer logarithms agree and the second term is zero.
Otherwise monomial dominance gives $W(m)<W(f)$; the integer difference has value at most one, so the second term still has value strictly below $W(f)$.
The zero monomial contributes zero.
The strict finite-sum inequality gives a numerator of value strictly below $W(f)$.
After division this proves the corrected logarithmic bound for a polynomial evaluation.
For a nonzero quotient, the corrected logarithmic derivatives subtract, using the quotient identity and $\log W(a/b)=\log W(a)-\log W(b)$.
The two terms have value strictly below one, hence so does their difference.
Consequently the corrected logarithmic bound holds for all nonzero $f$.

If now $W(f)\le1$, write
$$
\delta(f)=\bigl(\delta(f)/f+\log W(f)\bigr)f-(\log W(f))f .
$$
The first term has value strictly below one.
If $W(f)=1$, then $\log W(f)=0$, so the second term is zero.
If $W(f)<1$, the bound on integer values again makes the second term strictly below one.
The strict subtraction inequality gives $W(\delta(f))<1$.
For $f=0$ the same conclusion holds directly.
This proves that the corrected logarithmic hypothesis on monomials is sufficient to send the valuation ring into its maximal ideal.

#### The determinant test and the distinguished valuation at infinity

The determinant lemma w571971 in [P.M06717 171–180](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L171-L180) uses a matrix $T$ indexed by the derivation frame.
Suppose $W$ has an element of value $\exp(-1)$ and the image of $k$ has valuation at most one.
Suppose that every row of $T$ defines a derivation combination preserving the valuation ring, in the sense that
$$
W(x)\le1\Longrightarrow W\left(\sum_a T_{ra}E_a(x)\right)\le1 .
$$
Let $s\ne0$ with $W(s)\le W(\det T)$.
Then the valuation subring satisfies w534867 for the factor $s^{-1}$.
Indeed it is a relative discrete valuation ring by the normalization fact.
A degree-one local determinant witness for $g$ is a tuple $u$ in that ring with $v(g)\le v(\Delta_E(u))$.
The entries of the matrix $T(E_a(u_i))$ all lie in the ring by the row assumption.
Its determinant belongs to the ring by the determinant expansion into sums of signed products.
This determinant equals $\det T\cdot\Delta_E(u)$.
Thus $W(s)W(g)\le W(\det T)W(\Delta_E(u))\le1$.
Divide by $W(s)>0$ and use equivalence of the valuation of the subring with $W$.
This gives the required inequality $v(g)\le v(s^{-1})$.

The auxiliary determinant identity w838509, [P.M06717 155–159](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L155-L159), factors the determinant of an option-indexed matrix whose none row is zero on the some columns.
Reindexing by the sum of the original index set and a singleton makes the matrix block triangular.
Its determinant is the none-none entry times the determinant of the some-some submatrix.
The source uses this factorization for the non-diagonal matrix at a weighted coefficient place.

For the given two frames the compatibility calculation in [P.M06717 185–198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L185-L198) is
$E_{\rm none}(\iota(c))=0$ and $E_{\rm some(b)}(\iota(c))=\iota(D_b c)$.
It follows by expanding the restriction of $E_r$ in the original dual frame.
The coefficients in that expansion are its evaluations on the original basis and therefore the prescribed Kronecker symbols.
Also $E_r(y)$ is one for none and zero for some.
Polynomial induction using these identities shows that differentiation by each $E_r$ carries polynomial evaluations to polynomial evaluations.
For the none index the resulting polynomial is exactly the formal derivative.
If $y$ were algebraic over $K$, evaluating the derivative of its minimal polynomial would therefore give zero.
Separability in characteristic zero contradicts that equality.
Thus y is transcendental and in particular nonzero (lines 199–204).

The finite-place result fin in [P.M06717 206–214](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L206-L214) strengthens v185148 for use with the determinant bound.
It suffices to test integrality at every relative DVR satisfying w534867 for $E,y^{-2}$ and containing the polynomial evaluations.
For a valuation in v185148, the denominator condition gives $xq(y)=p(y)$ with $W(q(y))=1$ whenever $W(x)\le1$.
Differentiate this equality by $E_r$.
The polynomial derivative result supplies polynomial representatives of $E_r(p(y))$ and $E_r(q(y))$.
Both have valuation at most one by the finite-place hypothesis.
The equation
$$
E_r(x)q(y)=E_r(p(y))-xE_r(q(y))
$$
then gives $W(E_r(x))\le1$ after using $W(q(y))=1$.
Apply w571971 with the identity matrix and $s=y^2$.
The determinant is one and $W(y^2)\le1$ because $y$ is a polynomial evaluation.
Thus every test valuation in v185148 has the required differential bound.
The given integrality assumption implies the condition of that lemma, yielding a polynomial representative of $f$.

For the distinguished valuation $W_\infty$ constructed by v467638 in [P.M06717 215–237](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L215-L237), use the trivial coefficient valuation and the weight $\exp(1)$.
The Gauss formula gives $W_\infty(\iota(c)y^a)=\exp(a)$ for $c\ne0$.
It has monomial dominance, $W_\infty(y)=\exp(1)$ and $W_\infty(y^{-1})=\exp(-1)$.
The original coefficient field has value at most one.
To obtain the differential bound take the diagonal matrix with none entry $y^2$ and every some entry one.
Its determinant is $y^2$.
For each some index $b$, the derivative on a monomial is $\iota(D_b c)y^a$.
With trivial coefficient valuation, its value is at most that of the original monomial, including when $c=0$.
The non-strict derivative lemma therefore shows that $E_{\rm some(b)}$ preserves the ring.
For the none row take $\delta=-yE_{\rm none}$.
Its logarithmic derivative on a nonzero monomial of degree $a$ is $-a$.
Since the value of that monomial is $\exp(a)$, the corrected logarithmic derivative is zero.
The strict derivative lemma gives $W_\infty(\delta f)<1$ whenever $W_\infty(f)\le1$.
By discreteness this is at most $\exp(-1)$.
Multiplying by $W_\infty(y)=\exp(1)$ gives $W_\infty(y^2 E_{\rm none}(f))\le1$.
Hence all rows of the diagonal matrix satisfy the determinant test.
The resulting differential bound is w534867 for $E,y^{-2}$, as desired.
The normalized value formula measures polynomial degree, not the weighted degree of a coefficient.

#### Constructing the weighted valuation over an adapted coefficient place

The principal construction v439092 in [P.M06717 239–356](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L239-L356) fixes a valuation subring $P$ of $K$ and an adapted transcendence basis $u$ with distinguished coordinate $u_i$ a uniformizer.
Choose a dual frame $D'$ for $u$ using w846000.
The frame comparison gives a nonzero determinant $J_0=\Delta_D(u)$ and the identity
$$
\Delta_D(u)\Delta_{D'}(z)=1.
$$
This follows by applying the comparison to the original dual coordinates $z$ whose determinant in $D$ is one.
The adapted-basis theorem supplies a relative DVR, membership of all $u_j$ in $P$, and the determinant estimates for the adapted frame.
Choose a normalized valuation $v$ equivalent to the valuation of $P$.
Every uniformizer $\pi$ of $P$ has $v(\pi)=\exp(-1)$:
the strict inequality gives the upper bound by the normalized-value fact, and maximality among elements of value below one gives the reverse bound using the normalized uniformizing element.
This applies in particular to $u_i$.

Define $\rho_b=u_i$ at $b=i$ and $\rho_b=1$ otherwise.
Then $\prod_b\rho_b=u_i$.
The source proves
$$
v(\rho_bD'_b(c))\le v(c)\qquad(c\in K).
$$
For this use the first adapted-basis determinant estimate on the tuple obtained by replacing coordinate $b$ of $u$ by $c$.
The determinant in the dual frame is $D'_b(c)$ by the identity matrix with one replaced column.
The product of the tuple entries is $c\prod_{j\ne b}u_j$.
For $b=i$, the adapted estimate and the at-most-one values of the other coordinates give the bound with the extra factor $u_i$.
For $b\ne i$, the product includes $u_i$; cancel its positive valuation after bounding the remaining factors by one.
This yields the bound without an extra factor on $D'_b(c)$.
Equivalence of $v$ and the original valuation transfers these inequalities.

The stronger bound at the distinguished index is proved in lines 265–279.
For $c\ne0$ set $m=\log v(c)$, an integer which can be negative.
Then $v(cu_i^m)=1$ by normalization.
The tuple obtained by replacing coordinate $i$ of $u$ with $cu_i^m$ belongs to $P$.
Apply the strict part of the adapted-basis estimate to this tuple.
The replaced-coordinate determinant identity and integer-power Leibniz rule give
$$
u_iD'_i(cu_i^m)=(u_iD'_i(c)/c+m)(cu_i^m).
$$
The last factor has value one.
Consequently the strict estimate becomes
$$
v(u_iD'_i(c)/c+\log v(c))<1.
$$
This proves the precise logarithmic hypothesis needed for the rational-function derivative lemma.

Let $\mu$ be the weight at $P$.
Choose positive integer $\alpha$ and nonnegative integer $\beta$ as follows:
if $\mu=0$ use $\alpha=1,\beta=0$;
if $\mu>0$ use $\alpha=\mu,\beta=1$.
Write $v(J_0)=\exp(j)$, possible because $J_0\ne0$.
Set $\tau=\beta-\alpha(j+1)$.
Use the Gauss extension for the coefficient valuation $v^\alpha$ and the weight $\exp(\tau)$.
The power map on the value group is order preserving because $\alpha>0$.
It gives a valuation $W$ with monomial dominance and
$$
W(\iota(c)y^a)=v(c)^\alpha\exp(a\tau).
$$
For nonzero $c$ with $v(c)=\exp(m)$ this becomes $\exp(\alpha m+a\tau)$.
The restriction to coefficients is $W(\iota(c))=v(c)^\alpha$, including zero.
The image of $k$ has value at most one because $P$ is relative over $k$.
Integers also belong to the valuation ring.

Define $Y=\iota(J_0/u_i)y$.
The coefficient quotient has value $\exp(j+1)$ under $v$, so $W(Y)=\exp(\beta)$ by the definition of $\tau$.
For each original index $b$ introduce the derivation on $M$ given by
$$
\delta_b=\sum_a\iota(\rho_bD'_b(z_a))E_{\rm some(a)}.
$$
It kills $y$ because all the some derivations kill $y$.
On $\iota(c)$ it agrees with $\iota(\rho_b D'_b(c))$ by expanding $D'_b$ in the original dual frame $D$ and using the compatibility of $E$ with the coefficient embedding.
The non-strict derivative lemma applied to $y E_{\rm none}$ shows $W(yE_{\rm none}(x))\le W(x)$.
On monomials this derivation multiplies by the natural degree, whose valuation is at most one.
The same lemma applied to $\delta_b$ gives $W(\delta_b(x))\le W(x)$.
On monomials the coefficient inequality is the one proved for $\rho_b D'_b$, raised to the positive power $\alpha$.
Multiplication by the unchanged $y^a$ factor preserves it.

The derivation for the strict estimate is
$$
\Lambda=\alpha\delta_i-\tau y E_{\rm none}.
$$
For a nonzero monomial $q=\iota(c)y^a$ the corrected logarithmic derivative is
$$
\Lambda(q)/q+\log W(q)
=\alpha\,\iota(u_iD'_i(c)/c+\log v(c)).
$$
Indeed the $-\tau a$ from differentiation cancels the $a\tau$ in the logarithm of $W(q)$.
The valuation of the right-hand side is at most the $\alpha$th power of the value of the inner coefficient, because the natural scalar $\alpha$ has value at most one.
It is strictly below one by the distinguished coefficient bound and positivity of $\alpha$.
Hence $W(\Lambda x)<1$ on the valuation ring.

There is an element of value $\exp(-1)$ in both weight cases.
For $\mu=0$ use $\iota(u_i)$ since $\alpha=1$.
For $\mu>0$ use $Y^{-1}$ since $\beta=1$.
This checks the discrete-valuation hypothesis of the determinant test without assuming that a scaled valuation on the coefficient field alone is normalized.

The matrix $T$ used in lines 323–346 has row none given by the derivation $yE_{\rm none}$.
Its some rows at $b\ne i$ are the $\delta_b$.
The row at $i$ is $Y\Lambda$.
These rows have the required non-strict bounds on the valuation ring.
For the exceptional row, if $\beta=0$ its multiplier has value one and the strict bound suffices.
If $\beta=1$, discreteness gives $W(\Lambda x)\le\exp(-1)$ and multiplication by $W(Y)=\exp(1)$ gives the at-most-one bound.
The none row vanishes in the some columns.
The block determinant identity therefore gives the none entry $y$ times the determinant of the some block.
The row factors in that block are $\iota(\rho_b)$ and, at the distinguished row, $Y\alpha$.
Their product is $Y\alpha\,\iota(u_i)$.
The remaining block is the embedded matrix $(D'_b(z_a))$.
Consequently
$$
\det T=yY\alpha\,\iota(u_i)\iota(\Delta_{D'}(z))
=\alpha y^2 .
$$
The last identity uses the definition of $Y$ and $J_0\Delta_{D'}(z)=1$.
The source rewrites $y^2$ as the determinant times the inverse of the nonzero scalar $\alpha$ from $k$.
This scalar inverse has value at most one, so $W(y^2)\le W(\det T)$.
Apply w571971 with $s=y^2$.
It gives the differential bound for $W$ and $y^{-2}$.
The construction has established the relative DVR and its determinant control as well as the coefficient-weight formula.

#### The exact ceiling-division test on a monomial

The last part of v439092, lines 347–356, proves the equivalence
$$
v_P(c\pi^{a-\lceil a/\mu\rceil})
\le v_P(J_0^a)
\quad\Longleftrightarrow\quad W(\iota(c)y^a)\le1
$$
for every uniformizer $\pi$ of $P$.
The source's ceiling division by zero is zero, and the natural-number subtraction is the truncated one.
If $c=0$, both inequalities are immediate.
For $c\ne0$ write $v(c)=\exp(m)$.
The comparison on the left, transported to the normalized valuation, is the integer inequality
$$
m-(a-\lceil a/\mu\rceil)\le aj.
$$
For $\mu=0$ this is $m\le a(j+1)$.
The exponent on the right is then $m-a(j+1)$, since $\alpha=1,\beta=0$.
Thus the two conditions agree.
For $\mu>0$ use $\lceil a/\mu\rceil\le a$, which follows from positivity of $\mu$.
The truncated subtraction can consequently be cast as ordinary integer subtraction.
The left inequality is equivalent to $\lceil a/\mu\rceil\le a(j+1)-m$.
The lemma v952775, [P.M06717 160–164](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L160-L164), states that for a positive $\mu$ and integer $x$, this ceiling bound by $x$ is equivalent to $a\le\mu x$.
If $x<0$, both inequalities are false since $a\ge0$ and $\mu>0$.
For nonnegative $x$, lift it to a natural number and apply the usual ceiling-division inequality.
With $x=a(j+1)-m$ the latter inequality becomes
$\mu m+a(1-\mu(j+1))\le0$.
This is exactly the nonpositive logarithm condition on $W(\iota(c)y^a)$ for $\alpha=\mu,\beta=1$.
The proof preserves the zero-weight case and does not replace ceiling division by real division.

#### Assembling the forward membership implication

Return to w993186 in [P.M23314 9–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L9-L32).
The section-properties input identifies $s\in R_a$ with the adapted local inequality at every relative DVR of $K$ and every uniformizer.
The source records a span lemma: for any valuation $W$ on $M$ into $\mathbb Z^{\mathrm m0}$ with value at most one on the image of $k$, if each generator of $W_c$ has value at most $\gamma$, then every member of $W_c$ has value at most $\gamma$.
The generator case is the assumed bound.
The zero case is automatic.
Addition uses the valuation sum inequality, and scalar multiplication uses the at-most-one bound on scalars.
No finite basis of the submodule is required in this argument.
Let $I$ be the valuation ring of $W_\infty$ and $v_I$ its intrinsic valuation.
For all $f$ the inequality for the intrinsic valuation of its valuation subring
$v_I(f)\le v_I(y)^c$ is equivalent to the normalized inequality $W_\infty(f)\le\exp(c)$.
This follows by valuation equivalence and $W_\infty(y)=\exp(1)$.
Also $y^{-1}$ is nonzero and has value $\exp(-1)$.
By the strict-value fact every value strictly below one is bounded by that value.
Thus $y^{-1}$ satisfies the uniformizer predicate for the intrinsic valuation.

Take $\mathcal V$ to be the set of valuation subrings having the differential bound w380270 for $E,y^{-2}$ and containing $W_b$ for every natural number $b$.
In particular its definition is independent of the cutoff $c$ being tested.
The determinant condition for all members of $\mathcal V\cup\{I\}$ follows from this definition and the construction of $I$.
If $f\in W_c$, then by definition $f$ is integral in every member of $\mathcal V$.
For a generator $\iota(s)y^a$, the degree valuation gives zero for $s=0$ and $\exp(a)$ otherwise.
As $a\le c$, this value is at most $\exp(c)$.
The span lemma gives the same bound for every member of $W_c$.
Transport it to the intrinsic valuation to obtain the second condition.

#### Recovering a polynomial and its weighted coefficients

For the converse in [P.M23314 33–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L33-L49), suppose $f$ belongs to every ring in $\mathcal V$ and satisfies the degree bound at $I$.
First apply the finite-place lemma fin.
Every relative valuation subring with the differential bound and containing all polynomial evaluations also contains all of $W_b$ for each $b$.
This follows by span induction: a generator $\iota(s)y^a$ is a polynomial evaluation, and addition and multiplication by the image of $k$ preserve membership in the ring.
Such a valuation subring is therefore in $\mathcal V$.
The integrality of $f$ in these rings gives the hypothesis of fin.
Hence $f=p(y)$ for some polynomial $p\in K[T]$.
The degree valuation and monomial dominance give, for each nonzero coefficient $p_a$,
$$
\exp(a)=W_\infty(\iota(p_a)y^a)\le W_\infty(p(y))\le\exp(c).
$$
The integer exponent comparison gives $a\le c$.
Thus it remains only to show $p_a\in R_a$.

Consider a coefficient-field relative DVR $P$ for which there is an adapted basis $u$ and distinguished coordinate $u_i$ a uniformizer.
Construct the weighted valuation $W$ using $\mu(P)$ as above.
It has the differential bound.
By the local Jacobian input w931621, the local determinant predicate of degree $a$ with factor one at $P$ is equivalent to the valuation bound with $\Delta_D(u)^a$.
The monomial equivalence just proved turns this into
$$
w588642(D,P,a,s\pi^{a-\lceil a/\mu(P)\rceil},1)
\quad\Longleftrightarrow\quad W(\iota(s)y^a)\le1 .
$$
This equivalence holds for every uniformizer $\pi$ of $P$.
For each $s\in R_a$ the left side follows from the section-properties input.
Hence every monomial generator of every $W_b$ has value at most one for this valuation.
The span lemma gives integrality of the entire submodule at its valuation subring.
This subring consequently belongs to $\mathcal V$, and the assumed integrality gives $W(p(y))\le1$.
Monomial dominance yields $W(\iota(p_a)y^a)\le1$.
The reverse direction of the displayed equivalence gives the needed adapted inequality for $p_a$ at $P$.
This constructs the local bound w269440 in the source; it treats every degree including zero at an adapted place.

For a general relative DVR $P$, the dichotomy input w999701 gives either such an adapted basis or degree-one control for every element of $K$.
In the first case apply the local bound just obtained.
In the second case, for positive degree $a=b+1$, degree-one control of the desired twisted element and degree-$b$ control of one give degree-$a$ control by multiplication.
The degree-$b$ control of one is the $b$th power of its degree-one control.
The product of the two controlled elements is the desired element, and the value factors remain one.
The remaining case is degree zero.
There the local control predicate is equivalent to membership of $p_0$ in $P$, because the twist exponent is zero.
For each basis coordinate $z_j$ choose either $z_j$ or $z_j^{-1}$ belonging to $P$, using the valuation-ring property.
Let $S$ be the finite set of chosen elements.
The intermediate field generated by $S$ contains all $z_j$, since each $z_j$ is either a chosen element or its inverse.
Consequently $K$ is algebraic over $k(S)$ by the original basis property and enlargement of the coefficient field.
Use the support-from-adapted-valuations theorem w560818 with this finite set and $p_0$.
For every valuation ring in its adapted-basis test, the adapted-basis theorem supplies a uniformizer and permits replacement of the distinguished coordinate by that uniformizer.
The local bound w269440 at degree zero then gives membership of $p_0$ in that test ring.
The support theorem concludes membership in $P$ because $P$ contains the image of $k$ and the finite set $S$.
This handles degree zero in the second branch without deriving degree-zero control by dividing positive degrees.

We have obtained the required local adapted inequality for each coefficient at all relative DVRs and uniformizers.
The reverse section-membership equivalence of w605964 now gives $p_a\in R_a$.
For every index in the polynomial support its degree is at most $c$, as already proved using $I$.
The finite polynomial evaluation sum therefore lies in the span $W_c$.
This finishes the reverse implication of w867926 in [P.M23314 33–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L33-L67).
It uses the published support-from-adapted-valuations result and the published Jacobian dichotomy as inputs; it does not assume all coefficient valuations admit an adapted uniformizing basis.
The ring conditions and the bound at infinity play different roles in the membership proof.

See [the weighted Gauss value and its extension](../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L15-L96),
[normalization and derivative estimates](../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L98-L169),
[the determinant criterion and infinity valuation](../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L172-L242),
[the weighted adapted-place construction](../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L244-L361),
and [the valuation-intersection assembly](../Edition/P/UniformPoints/G/GradedSpacesAsValuationIntersections.lean#L14-L72).

### From bounded ratios to a bounded general-type presentation

The next two assembly inputs connect bounded generators to the fibre-power obstruction. The first is [P.M05357 10–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05357.lean#L10-L95), original `w033404` (reading [height_basis_change_of_bounds](../Edition/P/UniformPoints/T/TraceHeightBoundAssembly.lean#L15-L100)). Its target P.M16746 47–53 is a bounded presentation of a positive-transcendence-degree general-type subfield of $R/\Omega$. Here $k$ has characteristic zero and $\Omega$ is relatively algebraically closed in $R$. The starting ratios $w_i$ generate a nontrivial general-type subfield of $L/F$, where $F$ is an algebraic closure of $\Omega$ and $j:R\to L$ is the supplied compatible embedding. The hypotheses give $L=F(j(R))$ and $\operatorname{trdeg}_F L=\operatorname{trdeg}_\Omega R$. The ratios lie in the field generated over $\Omega$ by $j(R)$ and $\omega\in F$. The tuple $z$ is a transcendence basis of $R/k$ with the additional height and primitive-element data in the hypothesis. Write $H(k,z,b,x)$ for the source's valuation height predicate at exponent $b$.

**Trace generators (P.M05357 20–45).** Each of $\omega$, the ratios $w_i$, and the images of the generators $e_i$ of $\Omega/k$ satisfies a nonzero polynomial relation over the coordinates $j(z)$ of total degree at most $s$. The leading-coefficient lemma gives integrality over $k(j(z))$, minimal polynomial degree at most $s$, and a nonzero multiplier $j(\phi_a)$ with both $j(\phi_a)$ and $j(\phi_a)a$ satisfying $H$ at exponent $s$. The multiplier can be taken in $j(R)$ since $k(j(z))\subseteq j(R)$. Apply this also to $\omega$, with multiplier $\phi_1$.

The trace lemma [P.M67306 30–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L30-L107), original `w911475`, extends the embeddings of $\Omega(\omega)$ in $F$ to maps $\alpha_a$ of $L$ fixing $j(R)$. There are at most $s$ such embeddings. Their distinct values on $\omega$ are roots of the supplied nonzero polynomial of degree at most $s$. For $m<s$, form elements $c_{i,m}$ of $R$ satisfying

$$
j(c_{i,m})=\sum_a\alpha_a(\omega^m w_i),
$$

where $\omega$ denotes its image in $L$ on the right. Existence follows by expressing the summands in the simple algebraic extension of $j(R)$ and using the trace of powers of $\omega$. Lagrange interpolation on the distinct conjugates of $\omega$ expresses each $\alpha_a(w_i)$ in the $F$-linear span of the $j(c_{i,m})$. Thus the compositum of the conjugate subfields over $F$ is exactly $F(j(\Omega(c)))$. The lemma also proves that not all $c_{i,m}$ are algebraic over $\Omega$, using the nontriviality of $F(w)$ and algebraic closedness of $F$. The general-type base-change input applies to each conjugate subfield. The supplied compositum input and descent input then show that $D=\Omega(c)$ itself is of general type.

**A single bounded multiplier (P.M05357 46–66).** Height predicates transfer across the embeddings in the argument, by P.M67306 12–28. For a trace generator, multiply by $\phi_1^m\phi_{w_i}$. Its height and the height of its product with $c_{i,m}$ are bounded by $sm+s\le s^2+s+1$, using the sum formula and the fact that the conjugate maps fix $j(R)$. Use each generator’s own multiplier for $e_i$, the supplied $\phi_0$ for the original primitive element and $1$ for each coordinate of $z$. The common-multiplier lemma in [P.M86469 9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L9-L15) takes the product of the nonzero multipliers. There are at most $s+s^2+(s+1)$ entries in the combined tuple, so the uniform exponent is

$$
b=(s+s^2+(s+1))(s^2+s+1).
$$

The multiplier itself and all scaled entries satisfy $H$ at exponent $b$.

**A bounded equation for the descended field (P.M05357 67–95).** The relative-generator lemma [P.M86469 51–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L51-L74) selects a transcendence basis $u$ of $D/\Omega$ from the trace generators and a primitive element $\theta$ in the $k$-linear span of the $e_i$ and $c_{i,m}$ in $D$. The tuple consisting of $\theta$, the given basis $t$ of $\Omega/k$, and $u$ generates $D$ over $k$. The combined basis $(t,u)$ has size $q+d\le s$ by the transcendence degree of $R/k$. The inequality $d>0$ follows from the nonalgebraic trace generator. If $\phi$ is the common multiplier, the height bound applies to $\phi\theta$ by closure of the height submodule under linear combinations (P.M05357 83–87). The source also scales the original primitive element of $R$ by a nonzero element of $k(z)$, preserving generation and bounding its height at exponent $s^2+s$. Now the bounded-relation lemma [P.M86469 23–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L23-L50) applies to the algebraically dependent tuple $(\theta,t,u)$ and gives a nonzero vanishing polynomial $P$ over $k$. Its degree and the number of basis coordinates satisfy

$$
q+d+\deg P
\le s+(s+1)s\bigl(2(s+1)b+(s^2+s)s+1\bigr)^s
\le \operatorname{ackIterate}(7,100^2,s).
$$

The last inequality is the separate growth lemma P.M86469 75–78. This is the bounded presentation, with the field equality inside $R$ as well as the degree bound.

### The integer relation among scaled logarithmic derivatives

The graded section criterion uses the integer relation w246220. The wrapper in [P.M30658 6–6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30658.lean#L6-L6) obtains it from the frame hypothesis w846000 by w059844 in [P.M06180 59–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L59-L126).
It is a theorem about a finite transcendence basis $\xi$ of a finitely generated characteristic-zero extension $K/k$, with the dual derivations $D_i$.
For $J\in K^\times$, put $\gamma_i=\xi_iD_i(J)/J$.
If $\operatorname{trdeg}_{k(\gamma)}K\ge2$, then for any prescribed index $i_0$ there are integers $a_i$, not all zero, and an integer $C$ satisfying
$$
a_{i_0}=0,\qquad \sum_i a_i\gamma_i=C.
$$
The proof constructs a derivation over $k$ whose logarithmic derivatives on the $\xi_i$ are rational numbers, one of them equal to one and another equal to zero.
It also proves that its logarithmic derivative on $J$ is rational.
The integer coefficients arise at the end by simultaneous denominator clearing.
Neither algebraic closedness of $k$ nor a rationality assumption on the original $\gamma_i$ is required.

#### Transferring algebraicity and passing to the field of constants

The coefficient-field lemma up in [P.M06180 8–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L8-L11) allows fields $A,B$ with algebra maps to $K$.
It assumes that the image of $A$ is contained in the image of $B$.
There is no need to specify an algebra structure of $B$ over $A$ in that statement.
Suppose $x\in K$ is algebraic over $A$, witnessed by a nonzero polynomial $P\in A[T]$ with $P(x)=0$.
Map $P$ to $K[T]$.
Every coefficient of the resulting polynomial belongs to the image of $B$, by the coefficient-map identity and the image inclusion.
The polynomial lifting theorem used in line 10 consequently supplies $Q\in B[T]$ whose image in $K[T]$ is that same polynomial.
The image of $P$ is nonzero since the algebra map from the field $A$ is injective.
Thus $Q$ cannot be zero.
Evaluating the equality of the mapped polynomials at $x$ proves that $Q(x)=0$.
This proves algebraicity over $B$ without choosing a compatible tower of all three fields.

The lemma up' in lines 12–13 applies this to a set $S\subset K$ contained in $\{t\}\cup A$, where now $A$ is an intermediate field of $K/k$.
The field $A(t)$ contains $A$ and $t$, hence contains $S$.
By the intermediate-field adjoin property it contains $k(S)$.
Thus the image-inclusion hypothesis of up holds for the fields $k(S)$ and $A(t)$.
Algebraicity of any $x$ over $k(S)$ implies algebraicity over $A(t)$.
The lemma w389279 in lines 14–17 uses this kind of algebraicity for a single adjoined element:
if every $x\in K$ is algebraic over $k(t)$, then $2\le\operatorname{trdeg}_k K$ is impossible.
In the proof the algebraicity over the intermediate field is converted to algebraicity over the algebra generated by the singleton.
The cardinality bound on transcendence degree for an algebraic extension of a generated algebra is then at most the cardinality one of that singleton.
This argument covers an algebraic $t$ as well as a transcendental $t$.

For a derivation $\eta$ of $K$ over $k$, the definition w220534 in [P.M06180 18–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L18-L25) constructs the intermediate field
$$
F_\eta=\{u\in K:\eta(u)=0\}.
$$
The product rule shows that the product of two elements of this set is again in it.
Additivity gives closure under addition.
The image of $k$ belongs to the set by the defining scalar condition of a $k$-derivation.
The inverse derivative identity gives closure under inverses, including the field convention at zero.
These are the closure fields of the intermediate-field structure in the source.
The next definition v957874 equips the same function $\eta:K\to K$ with the structure of a derivation over $F_\eta$.
For $a\in F_\eta$ and $u\in K$ one has
$\eta(au)=a\eta(u)+u\eta(a)=a\eta(u)$.
Together with the unchanged additive and Leibniz laws this verifies the new scalar condition.
There is no change to the values of the derivation.

The vanishing lemma w684590 in [P.M06180 27–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L27-L32) assumes that $K$ is algebraic over $k(S)$ and that $\eta$ vanishes on $S$.
Because $S$ is contained in $F_\eta$, the coefficient-field lemma gives algebraicity of $K$ over $F_\eta$.
This is applied to each $x\in K$ separately to obtain integrality over that field.
The field $F_\eta$ has characteristic zero by inheritance from the ambient characteristic-zero fields.
Use the derivation over $F_\eta$ and the minimal polynomial $p$ of $x$ over $F_\eta$.
Differentiating the equality $p(x)=0$ gives
$$
p'(x)\eta(x)=0.
$$
The minimal polynomial is irreducible, and in characteristic zero it is separable, so $p'(x)\ne0$.
Consequently $\eta(x)=0$.
Extensionality for derivations gives $\eta=0$ on all of $K$.
The generating set is only assumed to generate a field over which $K$ is algebraic; it need not generate the whole field $K$.
That distinction is important when the lemma is later applied to the enlarged coordinate set rather than to the original basis.

#### Rational eigenvalues in a one-variable algebraic extension

The lemma w117377, [P.M06180 33–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L33-L53), starts with nonzero $t,x\in K$, a derivation $\delta$ over $k$ and $\lambda\in k$ satisfying
$$
\delta(t)=t,\qquad \delta(x)=\lambda x .
$$
Here and below a scalar from the coefficient field in a product is understood to be mapped into $K$.
Assume every element of $K$ is algebraic over $k(t)$.
The lemma proves $\lambda\in\mathbb Q$ inside $k$.
Suppose instead that $\lambda$ is not equal to the image of any rational number.
For nonnegative integer exponent pairs $\alpha=(\alpha_0,\alpha_1)$, consider the scalars
$$
\lambda_\alpha=\alpha_0+\alpha_1\lambda.
$$
The source indexes these pairs by finitely supported functions on $\operatorname{Fin}(2)$.
If $\lambda_\alpha=\lambda_\beta$ and $\alpha_1\ne\beta_1$, the denominator $\alpha_1-\beta_1$ is nonzero in $k$ by characteristic zero.
Solving the equality gives
$\lambda=(\beta_0-\alpha_0)/(\alpha_1-\beta_1)$.
The quotient is the image of a rational number, contrary to the assumption.
Thus $\alpha_1=\beta_1$.
Cancelling the equal second summands and using injectivity of natural-number casts gives $\alpha_0=\beta_0$.
Equality of both coordinates gives equality of the finitely supported functions.
Hence the map from exponent pairs to eigenvalues is injective.

Each element $t^{\alpha_0}x^{\alpha_1}$ is nonzero because $t,x$ are nonzero.
The source uses the power derivative rule in the form
$\delta(u^m)=mc\,u^m$ whenever $\delta(u)=cu$, with $m$ a natural number.
The zeroth-power case is the derivative of one.
Combining the two power formulas with Leibniz gives
$$
\delta(t^{\alpha_0}x^{\alpha_1})
=(\alpha_0+\alpha_1\lambda)t^{\alpha_0}x^{\alpha_1}.
$$
Thus the displayed family consists of nonzero eigenvectors of the $k$-linear endomorphism underlying $\delta$, with pairwise distinct eigenvalues.
The eigenvector independence theorem gives linear independence over $k$.
In particular every finite linear relation among the monomials has all its coefficients zero.
If a polynomial in two variables vanishes at $(t,x)$, expand its evaluation as the sum of its coefficients times these monomials over the finite support.
Linear independence forces each coefficient on that support to vanish.
Every coefficient off the support already vanishes.
By polynomial extensionality the polynomial is zero.
This proves algebraic independence of $(t,x)$ over $k$.
It implies $2\le\operatorname{trdeg}_k K$, contradicting w389279 under the hypothesis of algebraicity over $k(t)$.
Therefore the original $\lambda$ is rational.

The companion lemma v343061, [P.M06180 54–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L54-L57), permits an eigenvalue $\lambda\in K$ rather than initially in $k$.
Its extra hypothesis is $\delta(\lambda)=0$.
The algebraicity hypothesis is now over $F_\delta(t)$.
Regard $\lambda$ as an element of $F_\delta$, and regard $\delta$ as a derivation over that field by v957874.
The equations on $t$ and $x$ are unchanged.
The characteristic-zero structures are inherited by $F_\delta$ and $K$.
Apply w117377 with coefficient field $F_\delta$.
It gives a rational number whose image in the constant field is $\lambda$ as a member of that field.
Mapping the equality into $K$ and commuting the map with rational casts proves the desired equality there.
The condition that the eigenvalue be constant for $\delta$ is essential to this invocation.

#### Choosing a maximal coordinate subset and a distinguished derivation

In the proof of w059844, write $G=k(\gamma)$.
The original frame hypothesis gives finite generation of $K/k$, algebraicity over $k(\xi)$ and the duality equations $D_i(\xi_j)=\delta_{ij}$.
Every $\xi_j$ is nonzero by algebraic independence.
The finite set of indices is denoted by $\sigma$ as in the original.
For $T\subseteq\sigma$, put
$$
G_T=k(\{\gamma_j:j\in\sigma\}\cup\{\xi_j:j\in T\}).
$$
Consider subsets $T$ for which $K$ is not algebraic over $G_T$.
The singleton $\{i_0\}$ has this property.
Otherwise the coefficient transfer up' would give algebraicity of $K$ over $G(\xi_{i_0})$.
The single-adjunction bound w389279, with base field $G$, would contradict the given $\operatorname{trdeg}_G K\ge2$.
Since $\sigma$ is finite, there exists a maximal such $T$ containing $\{i_0\}$.
It is not all of $\sigma$:
if every index belonged to $T$, then $G_T$ would contain $k(\xi)$.
The original algebraicity over $k(\xi)$ and the coefficient-transfer lemma would contradict the defining property of $T$.
Choose $i\notin T$.
By maximality, $K$ is algebraic over $G_{T\cup\{i\}}$.
The new index is distinct from the prescribed $i_0$.

In lines 71–72 the source derives the following stronger consequence:
for every intermediate field $A$ containing all $\gamma_j$ and all $\xi_j$ with $j\in T$, the extension $K/A(\xi_i)$ is algebraic.
Indeed the generating set of $G_{T\cup\{i\}}$ is contained in $\{\xi_i\}\cup A$.
Apply up' to each element of $K$.
In particular $K/G_T(\xi_i)$ is algebraic.
The element $\xi_i$ is transcendental over $G_T$, since algebraicity of $\xi_i$ over $G_T$ would make $G_T(\xi_i)/G_T$ algebraic and then make $K/G_T$ algebraic.
This would violate the maximal-subset property.
It follows that the singleton tuple $\xi_i$ is a transcendence basis of $K/G_T$.
Finite generation of $K/G_T$ follows from finite generation over $k$ by retaining a finite generating set under extension of the coefficient field.
Apply the original frame-existence theorem w846000 to this singleton basis.
Its dual derivation $D'$ over $G_T$ satisfies $D'(\xi_i)=1$.
After restricting scalars to $k$, set $\delta=\xi_iD'$.
Then
$$
\delta(\xi_i)=\xi_i,\quad
\delta(\xi_j)=0\ (j\in T),\quad
\delta(\gamma_j)=0\ (j\in\sigma).
$$
These are the only defining equations required of $\delta$ at this step.
The stronger algebraicity consequence above will later be used for its field of constants, rather than just $G_T$.

#### Commuting Euler derivations and the coefficients of $\delta$

Define $\theta_j=\xi_jD_j$, a $k$-derivation.
The duality equations give
$$
\theta_j(\xi_b)=
\begin{cases}\xi_b&j=b,\\0&j\ne b.\end{cases}
$$
Also $\gamma_j=\theta_j(J)/J$.
For any coefficient family $c_j\in K$, the sum of scaled derivations $\sum_j c_j\theta_j$ evaluates on $\xi_b$ to $c_b\xi_b$.
In particular, for any $k$-derivation $\eta$ let its coefficient at $j$ be $\eta(\xi_j)/\xi_j$.
The difference between $\eta$ and the sum of the scaled $\theta_j$ with those coefficients vanishes on every $\xi_b$.
Apply the vanishing lemma w684590 with $S=\operatorname{range}(\xi)$ and the original algebraicity over $k(\xi)$.
It gives the expansion
$$
\eta(f)=\sum_j\frac{\eta(\xi_j)}{\xi_j}\theta_j(f)
\qquad(f\in K).
$$
The expansion uses nonvanishing of the basis elements, not just the derivation-frame existence theorem.
It holds for arbitrary derivations over $k$.

The commutator of two Euler derivations is also a derivation over $k$.
It vanishes on every $\xi_b$: if neither index equals $b$, both iterated derivatives vanish; if exactly one equals $b$, the second application by the other index vanishes; if both equal $b$, the two iterated derivatives agree.
The vanishing lemma therefore proves $[\theta_a,\theta_b]=0$.
Apply it at $J$.
The quotient rule gives
$$
\theta_a(\gamma_b)
=\frac{\theta_a\theta_b(J)}{J}
 -\frac{\theta_b(J)\theta_a(J)}{J^2}.
$$
The analogous expression with $a,b$ exchanged is equal, by the commutator identity and commutativity of multiplication.
Hence $\theta_a(\gamma_b)=\theta_b(\gamma_a)$.
This symmetry, proved in lines 87–91, is the relation needed to differentiate the coefficient equations.

Set $c_j=\delta(\xi_j)/\xi_j$.
Then the expansion above gives $\delta=\sum_j c_j\theta_j$.
We have $c_j=0$ for $j\in T$ and $c_i=1$ from the defining equations of $\delta$.
For each index $a$, the expansion applied to $\gamma_a$ gives
$$
0=\delta(\gamma_a)=\sum_j c_j\theta_j(\gamma_a)
=\sum_j c_j\theta_a(\gamma_j).
$$
The last equality uses the symmetry just established.
In fact, for every derivation $\eta$ over $k$,
$$
\sum_j c_j\eta(\gamma_j)=0.
$$
To prove this stronger equation, expand $\eta$ in the $\theta_a$ basis.
Distribute the finite sums, exchange their order and factor out the coefficient $\eta(\xi_a)/\xi_a$.
The inner sum is the preceding zero sum for $\theta_a$.
This proves the assertion without assuming $\eta$ commutes with $\delta$.

#### Constancy of the logarithmic coefficients

The next step proves $\delta(c_j)=0$ for all $j$, not merely for the indices already in $T\cup\{i\}$.
Consider the derivation
$$
\zeta=\sum_j\delta(c_j)\theta_j.
$$
The source uses the enlarged generating set $\operatorname{range}(\gamma)\cup\{\xi_j:j\in T\cup\{i\}\}$.
On each $\xi_j$ with $j\in T$, $\zeta(\xi_j)=\delta(c_j)\xi_j=0$ since $c_j=0$.
For $\xi_i$ this holds because $c_i=1$ and the derivative of one is zero.
For a generator $\gamma_a$, differentiate the equation $\sum_j c_j\theta_a(\gamma_j)=0$ by $\delta$.
By the product rule this gives
$$
\sum_j\delta(c_j)\theta_a(\gamma_j)
+\sum_jc_j\delta(\theta_a(\gamma_j))=0.
$$
Use the stronger equation for the derivation $\eta=[\delta,\theta_a]$.
Since $\delta(\gamma_j)=0$ for every $j$, its commutator value on $\gamma_j$ is $\delta(\theta_a(\gamma_j))$.
Thus the second sum in the displayed equality vanishes.
By the symmetry of the derivatives of $\gamma$, the first sum is precisely $\zeta(\gamma_a)$.
Consequently $\zeta$ vanishes on all the generators of $G_{T\cup\{i\}}$.
Maximality had shown that $K$ is algebraic over this field.
The vanishing lemma gives $\zeta=0$.
Evaluating this on each $\xi_j$ gives $\delta(c_j)\xi_j=0$.
Since $\xi_j\ne0$, we obtain $\delta(c_j)=0$, as required.
The proof in [P.M06180 100–112](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L100-L112) is what upgrades the coefficient family from arbitrary elements of $K$ to constants of the constructed derivation.

#### Rationality and clearing a single common denominator

Now take $F=F_\delta$.
It contains every $\gamma_j$ and every $\xi_j$ for $j\in T$, since $\delta$ vanishes on those elements.
The stronger algebraicity consequence of maximality shows that $K/F(\xi_i)$ is algebraic.
Set $t=\xi_i$; it is nonzero and $\delta(t)=t$.
For each $j$, set $x=\xi_j$ and eigenvalue $\lambda=c_j$.
The equation $\delta(\xi_j)=c_j\xi_j$ follows from the definition of $c_j$ and the nonzero coordinate.
The previous step gives $\delta(c_j)=0$.
All hypotheses of v343061 are therefore satisfied.
It yields $q_j\in\mathbb Q$ with $c_j=q_j$ in $K$.

Apply the same lemma to $x=J$.
By the derivation expansion and the definition of $\gamma_j$,
$$
\delta(J)=\left(\sum_j c_j\gamma_j\right)J .
$$
The eigenvalue $\sum_j c_j\gamma_j$ belongs to $F$:
each of its factors is killed by $\delta$ and the finite sum is killed as well.
The nonzero element $J$ satisfies the required eigenvalue equation.
Consequently there is $q_*\in\mathbb Q$ such that
$$
\sum_j c_j\gamma_j=q_*.
$$
These rationality conclusions are obtained before any integer coefficients are selected.

The source uses a finite family indexed by $\operatorname{Option}(\sigma)$ to include both $q_*$ at none and the $q_j$ at some indices.
The localization lemma for $\mathbb Q$ over $\mathbb Z$ gives a single nonzero integer $N$ and integers $A_o$ satisfying
$A_{\mathrm{none}}=Nq_*$ and $A_{\mathrm{some}(j)}=Nq_j$ after mapping to $\mathbb Q$.
Transport the equalities to $K$ by the rational cast.
Define $a_j=A_{\mathrm{some}(j)}$ and $C=A_{\mathrm{none}}$.
Then $a_j=Nc_j$ in $K$.
Since $c_i=1$, we have $a_i=N$ after the integer cast.
The integer cast is injective in characteristic zero, so $a_i$ is nonzero.
The prescribed index $i_0$ belongs to $T$; hence $c_{i_0}=0$ and injectivity of the same cast gives $a_{i_0}=0$.
Finally multiply the rational eigenvalue equation by $N$ and distribute across the finite sum.
The resulting identity is
$$
\sum_j a_j\gamma_j=C.
$$
This supplies the three requirements of w059844 in [P.M06180 113–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L113-L126).
In particular the relation is nontrivial even though it is required to vanish at a specified coordinate.
The wrapper w162504 takes w846000 as an argument. The [assembly](../Edition/P/UniformPoints/U/UniformCertificateAssembly.lean#L72-L73) (P.M22716 66–67) supplies the frame proof w803620.Top.w018664 and passes the resulting relation to the graded criterion.
It is the integer relation used to construct the obstructing valuation in the graded section proof.

See [coefficient transfer and constants](../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L13-L37),
[rational eigenvalues](../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L38-L62),
[the maximal subset and distinguished derivation](../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L64-L91),
[the commutator and constancy arguments](../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L92-L117),
[the integer relation](../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L118-L131),
and [the specialization](../Edition/P/UniformPoints/I/IntegerRelationCriterion.lean#L10-L12).

### The valuation and trace estimates inside the bounded presentation

Here are the intermediate arguments behind the bounded presentation in P.M05357. Throughout this subsection put $F_0=k(z)$ when $z$ is a transcendence basis of a characteristic-zero extension $K/k$. In the trace-descent application the ambient field, the parameter field and its algebraic closure play different roles; the notation $F_0$ here is only for the rational function field of a height calculation.

**The height submodule and pullback of valuations.** In [P.M82018 13–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L13-L17), $H(k,z,c,a)$ is the assertion $v_O(a)\le h_z(O)^c$ for every valuation subring $O$ of $K$ containing the image of $k$. Here $h_z(O)$ is the maximum of one and the valuations of all coordinates of $z$. In [P.M63374 14–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L14-L35), the ultrametric sum inequality and the fact that scalars from $k$ have valuation at most one give the height submodule.
In particular, a finite sum of elements of the same height exponent retains that exponent; it does not incur a factor equal to the number of summands. Products, on the other hand, add the exponents. A polynomial of total degree at most $c$ evaluated at $z$ belongs to this submodule at exponent $c$, by expanding into monomials and applying the product estimate and closure under scalar multiplication.

The maximum $h_z(O)$ is attained at $1$ or a coordinate $\beta=z_i$, and the chosen $\beta$ is nonzero. For an embedding $f:K\to L$ over $k$, [P.M67306 12–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L12-L28) (original `w428092`) compares valuations on $L$ and on the preimage valuation subring $f^{-1}O$ of $K$ through the equivalence
$$
v_{f^{-1}O}(a)\le v_{f^{-1}O}(b)
\iff a/b\in f^{-1}O
\iff v_O(f(a))\le v_O(f(b)),\qquad b\ne0.
$$
This comparison does not identify the value groups of the two valuations. Using the chosen $\beta$ and the comparisons with $1,z_i$, the proof finds $v_O(f(\beta))=h_{f(z)}(O)$. Apply the comparison to $b=\beta^c$. The condition of containing $k$ is also invariant under taking this preimage. One implication of the height equivalence now holds for every $O$ on $L$; the converse uses the extension theorem for valuation subrings to realize every valuation subring on $K$ as such a preimage. Thus
$$
H(k,f(z),c,f(a))\iff H(k,z,c,a).
$$
This is the precise reason that the trace-height proof may move estimates between the smaller field and its embeddings without changing their exponents. See the [reading proof](../Edition/P/UniformPoints/E/EmbeddingInvarianceAndConjugateFields.lean#L17-L33).

**A multiplier from a vanishing polynomial.** The lemma `lead` in [P.M63374 60–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L60-L88) starts with a nonzero polynomial $P$ of degree at most $c$ in one distinguished variable and a tuple of algebraically independent coordinates $u$; assume $P(a,u)=0$. Separate that variable to write
$$
P(T,U)=\sum_i P_i(U)T^i,\qquad q(T)=\sum_i P_i(u)T^i\in k(u)[T].
$$
The map $P_i\mapsto P_i(u)$ is injective by independence of $u$, so $q\ne0$. The proof verifies $q(a)=0$ by polynomial induction through the option-indexed variable equivalence. Put $d=\deg q$ and $r=P_d(u)$.
The coefficient-degree estimates and the height-submodule argument give $H(k,u,c,P_i(u))$ for all $i$, including $r$. Moreover $r\ne0$ and the minimal polynomial of $a$ over $k(u)$ has degree at most $d\le c$.

To prove $H(k,u,c,ra)$, fix a valuation $v=v_O$ containing the base field. If $v(a)\le1$ the result follows from the bound on $r$. In the other branch the identity
$$
ra^{d+1}=-\sum_{i<d}P_i(u)a^{i+1}
$$
and $v(a)\ge1$ imply
$$
v(ra)v(a)^d\le h_u(O)^c v(a)^d.
$$
The factor $v(a)^d$ is positive, so cancellation gives the bound. The source uses this argument rather than bounding $v(a)$ by itself; the multiplier must be in $k(u)$ so that multiplication by it preserves simple field generation. Compare [reading `lead`](../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L65-L93).

**The finite-dimensional space behind the trace-height estimate.** We next use the hypotheses of [P.M63374 92–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L92-L143): $[K:F_0]\le s$, a primitive element $b$ of $K/F_0$ with $H(k,z,c',b)$, and the valuation-to-degree input. That input implies that any element of $F_0$ satisfying $H(k,z,h,-)$ equals a polynomial evaluation at $z$ of degree at most $h$; the proof treats a zero element and an empty coordinate set separately before invoking the input at second exponent zero.

In the proof of `v800205`, choose the power basis $1,b,\dots,b^{d-1}$ of $K/F_0$, where $d=[K:F_0]$. The $k$-linear map
$$
T(a)=\bigl(\operatorname{Tr}_{K/F_0}(ab^i)\bigr)_{0\le i<d}
$$
takes values in $F_0^d$ (in Lean the coordinates are embedded in $K$). It has zero kernel by nondegeneracy of the trace pairing: if the trace against every power-basis vector vanishes, it vanishes against every element of $K$, hence $a=0$. The characteristic-zero hypothesis is used for this pairing.

For $a$ satisfying $H(k,z,c,a)$, the product $ab^i$ satisfies the height condition with exponent $h=c+c's$ since $i<d\le s$. To bound its trace the proof uses the minimal-polynomial coefficient estimate in [P.M82018 58–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L58-L76). If $m_a(X)$ denotes the minimal polynomial of the element under consideration, of degree $r$, this gives
$$
v_O((m_a)_j)\le h_z(O)^{h(r-j)}
$$
for $j\le r$. In particular the next-to-leading coefficient has height exponent at most $h$.
The trace is the negative of this coefficient multiplied by $[K:F_0(a)]$, with $a$ here denoting the element whose trace is taken. That positive integer has valuation at most one in every valuation ring. Thus the trace has height exponent $h$, and because it belongs to $F_0$, it is a polynomial in $z$ of degree at most $h$.

All these trace values therefore lie in the $k$-span of the evaluations of the exponent box with each exponent at most $c+c's$. This span has dimension at most $(c+c's+1)^{|\iota|}$, where $\iota$ indexes $z$. The product of $d$ copies has dimension at most $s(c+c's+1)^{|\iota|}$. Applying the injective trace map to any finite independent family $(a_\lambda)$ of height exponent $c$ proves
$$
|\{\lambda\}|\le s(c+c's+1)^{|\iota|}.
$$
This uses the span of the whole exponent box as an upper bound, rather than asserting that its monomials all have total degree at most $c+c's$. See [reading `card_linear_independent_height_le`](../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L119-L148).

**Producing the conjugate fields without assuming the ratios are fixed.** The trace-descent lemma [P.M67306 30–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L30-L107) uses the finite set $A$ of embeddings of $\Omega(\omega)$ in its algebraic closure $F$ over $\Omega$. Extend each embedding to $F$, and then use the supplied extension property to obtain $\alpha_a:L\to L$ fixing $j(R)$. Put $\rho_a=a(\omega)\in F$. The $\rho_a$ are pairwise distinct by extensionality on the power basis of the simple extension. Their images in $L$ are roots of the given nonzero polynomial; hence $|A|\le s$.
For any $x\in\Omega(j(R),\omega)=j(R)(\omega)$, express $x$ as a polynomial in $\omega$ with coefficients in $j(R)$; this is possible since $\omega$ is algebraic. For a term $j(r)\omega^\ell$,
$$
\sum_{a\in A}\alpha_a(j(r)\omega^\ell)
=j(r)\sum_{a\in A}\rho_a^\ell
=j(r)\operatorname{Tr}_{\Omega(\omega)/\Omega}(\omega^\ell)
$$
with the indicated embeddings into $L$. This belongs to $j(R)$. By linearity the same holds for $x$. In particular this proves the existence of $c_{i,m}\in R$ for the elements $\omega^m w_i$ used in the assembly; it does not require a prior trace map from all of $L$ to $R$.

For each $b\in A$, use the Lagrange interpolation polynomial $\ell_b\in F[T]$ with values $\ell_b(\rho_a)=\delta_{ab}$. Its degree is $|A|-1<s$. Inserting the sums defining the trace generators into
$$
\sum_{m=0}^{s-1}[\ell_b]_m\,j(c_{i,m})
=\sum_{a\in A}\ell_b(\rho_a)\alpha_a(w_i)
=\alpha_b(w_i)
$$
gives the necessary membership in the $F$-linear span of the images of the trace generators. Terms beyond the degree of $\ell_b$ are zero, not additional conjugates.

For the field equality, one inclusion follows by induction on the field generated by the $w_i$ over $F$: the conjugate maps send $F$ into $F$ and each conjugated generator belongs to that span. For the reverse inclusion, every summand of $j(c_{i,m})$ is the image under some $\alpha_a$ of an element $\omega^m w_i$ of $F(w)$, hence belongs to the compositum of the conjugate fields. Adjoining all the trace generators over $\Omega$ and then extending to $F$ gives the same compositum.

If all $c_{i,m}$ were algebraic over $\Omega$, each $j(c_{i,m})$ would be integral over $F$, and the interpolation formula would make $\alpha_b(w_i)$ integral over $F$ for the embedding corresponding to the canonical inclusion of $\Omega(\omega)$. Transitivity of integrality through $F/\Omega$, followed by reflection through the injective map $\alpha_b$, shows $w_i$ algebraic over $\Omega$ and then over $F$. Since $F$ is algebraically closed, this contradicts nontriviality of $F(w)$. This gives a nonalgebraic trace generator, the precise input needed for positive relative transcendence degree. See [reading `exists_conjugates_and_generators`](../Edition/P/UniformPoints/E/EmbeddingInvarianceAndConjugateFields.lean#L35-L112).

### Extracting a bounded-degree basis witness from graded sections

The algebraicity-to-witness input w485410 is the result assembled in [P.M26442 6–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26442.lean#L6-L14).
Work in characteristic zero with the given finite transcendence bases and dual derivation frames on $K$ and $M=K(y)$. The six inputs of the assembly are supplied at [P.M22716 66–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L66-L67).
In dimension zero the proof applies this input directly ([P.M17768 39–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M17768.lean#L39-L43)). In positive dimension it first transfers a box to the whole field $M$ ([P.M17768 52–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M17768.lean#L52-L55)).
It says that if the weights are positive and the field $M=K(y)$ is algebraic over the field generated by the truncated graded section space of cutoff $c$, then there is a basis witness of degree at most
$$
2(1+(n+1)c),\qquad n=|\sigma|.
$$
Concretely, a [basis witness](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L17-L18) consists of a positive degree $m$, a transcendence basis $z'$ of $K/k$ and $g\ne 0$ with $g$ and every $g z'_i$ in $R_m$.
The main argument is v537254 in [P.M08700 141–223](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L141-L223).
It uses an integer relation among logarithmic derivatives to produce a valuation at which the claimed control of a monomial becomes impossible.
The valuation is constructed for a particular derivation; it is not chosen arbitrarily among the valuations defining the original section space.

#### Derivations and a valuation adapted to a logarithmic relation

Fix a derivation $\delta$ of $M$ over $k$.
The preliminary lemma v159054 in [P.M08700 8–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L8-L16) applies to any characteristic-zero coefficient field $F$ mapping to $M$ on which $\delta$ vanishes.
If $\delta(f)\ne0$, then $f$ is transcendental over $F$.
For a polynomial $P\in F[T]$, the chain-rule identity is
$$
\delta(P(f))=P'(f)\delta(f).
$$
The source proves it by polynomial induction on sums and monomials.
On a monomial the derivative of its coefficient vanishes by the hypothesis on $F$, leaving the power rule.
If $f$ were algebraic, apply the identity to its minimal polynomial.
That polynomial is irreducible and separable in characteristic zero.
Its derivative does not vanish at $f$.
The left side is $\delta(0)=0$ and the right side is a product of two nonzero elements, a contradiction.
This proof also works when $F$ is the field of constants of $\delta$, not just the original base $k$.

The logarithmic derivative rules in [P.M08700 17–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L17-L25) concern nonzero elements.
They give
$$
\frac{\delta(ab)}{ab}=\frac{\delta a}{a}+\frac{\delta b}{b},
\qquad
\frac{\delta(a^m)}{a^m}=m\frac{\delta a}{a}\quad(m\in\mathbb Z).
$$
The first follows from Leibniz and cancellation of the two nonzero denominators.
The second uses the integer-power derivative rule, so negative exponents are permitted.
Inducting over a finite set and applying the product rule gives the logarithmic derivative of a finite product as the sum.
The empty product has logarithmic derivative zero.
These rules are invoked for integer Laurent monomials in the valuation obstruction.

The lemma v233583, [P.M08700 46–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L46-L98), starts with a derivation frame $E$ on $M/k$, a coordinate tuple $\xi$ with nonzero entries and nonzero determinant $\Delta_E(\xi)$, and integers $a_i$ such that
$\delta(\xi_i)/\xi_i=a_i$.
Choose an index $j$ with $a_j\ne0$ and an integer $s$.
The goal is to find a relative discrete valuation ring $O$ and uniformizer $\pi$ such that every nonzero $f$ with $\delta(f)/f=r\in\mathbb Z$ satisfies
$$
r\ne0\ \Longrightarrow\ v_O(f)\ne1,\qquad
r=s\ \Longrightarrow\ 1\le v_O(f).
$$
In addition, for every tuple $u$ in $O$ the desired determinant bound is
$$
v_O(\Delta_E(u))\le
v_O(\pi)\,v_O\left(\frac{\Delta_E(\xi)}{\prod_i\xi_i}\right).
$$
The sign of $s$ is arbitrary; it determines a sign in the integer matrix construction.

Replace row $j$ of the identity matrix by the row $a=(a_i)$, obtaining an integer matrix $B$.
Its determinant is $a_j$ by the Cramer identity for the identity matrix.
Choose $\epsilon\in\{1,-1\}$ such that $s\epsilon a_j\le0$.
Let $N=\epsilon\operatorname{adj}(B)$ and $b=\epsilon a_j$.
Then $\det N\ne0$, $b\ne0$ and $sb\le0$.
The $j$th row of $B\operatorname{adj}(B)=(\det B)I$ gives
$$
\sum_l N_{li}a_l=
\begin{cases}b&i=j,\\0&i\ne j.\end{cases}
$$
Define $\eta_i=\prod_l\xi_l^{N_{li}}$.
These are nonzero because each $\xi_l$ is nonzero, including for negative exponents.
For any derivation $d$ over $k$, the logarithmic rules give
$$
\frac{d\eta_i}{\eta_i}=\sum_l N_{li}\frac{d\xi_l}{\xi_l}.
$$
In particular $\delta(\eta_j)/\eta_j=b$ and $\delta(\eta_i)=0$ for $i\ne j$.
Multiplying the matrix of logarithmic derivatives by $N$ and restoring the coordinate factors gives
$$
\Delta_E(\eta)
=\left(\prod_i\eta_i\right)
  \frac{\Delta_E(\xi)}{\prod_i\xi_i}\det N.
$$
Each factor is nonzero; the integer determinant stays nonzero in characteristic zero.
The Jacobian criterion for a dual derivation frame therefore shows that $\eta$ is a transcendence basis over $k$.
It is this basis, rather than the original $\xi$, that is adapted to the valuation.

The kernel of $\delta$ is an intermediate field $F$ of $M/k$.
The source constructs it using the sum, product and inverse derivative rules and vanishing on the image of $k$.
The lemma above makes $\eta_j$ transcendental over $F$, since $\delta(\eta_j)=b\eta_j\ne0$.
Apply the valuation-ring existence result w609828 to evaluation of $F[T]$ at $\eta_j$ and the prime element $T$.
The ring obtained has $v_O(\eta_j)<1$.
For any nonzero constant $f$ of $\delta$, use the nonzero constant polynomial with value $f$.
It is not divisible by $T$, giving $v_O(f)=1$.
In particular all $\eta_i$ for $i\ne j$ have valuation one.
More generally any nonzero polynomial in those coordinates over $k$ has valuation one, because its derivative is zero.
The nonvanishing of the polynomial evaluation follows from independence of the basis $\eta$.
These are exactly the conditions of the adapted-basis input w866873 for $\eta$ and index $j$.
It supplies the relative discrete valuation condition, a uniformizer $\pi$, and the local determinant comparison for a derivation frame dual to $\eta$.

For nonzero $f$ with logarithmic derivative $r$, the element $f^b\eta_j^{-r}$ has logarithmic derivative zero.
Its valuation is therefore one.
Consequently
$$
v_O(f)^b=v_O(\eta_j)^r.
$$
If $v_O(f)=1$, this equality forces $r=0$ because $0<v_O(\eta_j)<1$.
If $r=s$ and $v_O(f)<1$, raise the equality to the integer power $b$.
The left side is strictly below one, since $b^2>0$.
The right side is at least one because $sb\le0$.
This contradiction proves the second valuation assertion.
For the determinant assertion, choose the dual frame to $\eta$ and apply the local adapted-basis comparison to a tuple in $O$.
After change back to $E$, use the displayed determinant identity.
All factors $\eta_i$ except $\eta_j$ have valuation one, as does the nonzero integer determinant $\det N$.
For an integral tuple $u$, the adapted-basis comparison gives $v_O(\eta_j\Delta_{\rm dual}(u))<1$ ([P.M32657 44–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L44-L45)). By the definition of a uniformizer, this value is at most $v_O(\pi)$ ([P.M32657 24–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L24-L25), [P.M08700 95–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L95-L98)).
This gives the stated determinant bound with exactly one factor $v_O(\pi)$.
It is not a bound by a power depending on the integer entries of $N$.

#### Coefficients in the rational-function extension

For the main argument consider the tower $k\subset K\subset M=K(y)$ with the frames $D$ dual to $z$ and $E$ dual to $(y,z)$.
The compatibility lemma w568829 in [P.M08700 119–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L119-L127) computes $E_s$ on the image of $g\in K$:
$$
E_{\mathrm{none}}(\iota(g))=0,\qquad
E_{\mathrm{some}(j)}(\iota(g))=\iota(D_jg).
$$
It expands a derivation on the image of $K$ in the dual basis and uses the matrix of coordinate evaluations of $E$.
Also $E_{\mathrm{none}}(y)=1$.
Applying v159054 to this derivation shows that $y$ is transcendental over $K$.
The nonzero derivative of $y$ is why the field of coefficients can be taken to be $K$.

The coefficient-recovery lemma v804236 in [P.M08700 101–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L101-L113) concerns any family $R_a$ of $k$-submodules of $K$.
Let
$$
W_c=\operatorname{span}_k\{\iota(g)y^a:a\le c,\ g\in R_a\}.
$$
If $\iota(g)y^m\in W_c$, then $g\in R_m$.
To see this, prove by induction on span membership that every element of $W_c$ is the value of a polynomial over $K$ whose coefficient at degree $m$ belongs to $R_m$.
For a generator use a single monomial; its coefficient is the given $g$ if its degree equals $m$, and zero otherwise.
For zero use the zero polynomial.
For addition use the sum of the polynomial representatives and add their coefficients.
For scalar multiplication use the image of the scalar in $K$ and closure of $R_m$ under the original $k$-scalar multiplication.
The resulting polynomial evaluating to $\iota(g)y^m$ must be the monomial of degree $m$ with coefficient $g$, by injectivity of evaluation at the transcendental $y$.
Hence its coefficient belongs to $R_m$ as claimed.
This argument does not require that the family $R_a$ be nested.

The auxiliary lemma v447657, [P.M08700 26–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L26-L36), assumes a discrete valuation ring $I$ in which $y^{-1}$ is a uniformizer.
Every $f\in M$ then has $v_I(f)\le v_I(y)^h$ for some natural $h$.
If $f\in I$, take $h=0$.
Otherwise $f\ne0$ and $f^{-1}\in I$.
Choose an irreducible of the discrete valuation ring; $f^{-1}$ is associated to a nonnegative power of it.
The irreducible divides $y^{-1}$ since the latter belongs to the maximal ideal.
Its power associated to $f^{-1}$ thus divides the corresponding power of $y^{-1}$.
There is a $u\in I$ with $y^{-h}=f^{-1}u$, so $f=uy^h$.
Since $v_I(u)\le1$, this gives the required bound.
This is the argument used to recover a coefficient from integrality at all the other valuations without imposing a specified bound at $I$.

The determinant calculation w059037 in [P.M08700 128–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L128-L140) will be used twice.
Suppose each $f_i=\iota(g_i)y^{a_i}$, with $i$ in $\operatorname{Option}(\sigma)$.
The row indexed by none in the derivation matrix becomes, after multiplication by $y$, the row with entries $y^{a_i}\iota(a_i g_i)$.
Each row indexed by some $j$ already has entries $y^{a_i}\iota(D_jg_i)$.
Factor out $y^{a_i}$ from each coordinate column.
Taking determinants and commuting the embedding with the remaining determinant gives some $G\in K$ such that
$$
y^2\Delta_E(f)=\iota(G)y^{1+\sum_i a_i}.
$$
The extra exponent one comes from multiplying only the none row by $y$, then multiplying by a further $y$ to obtain the prescribed $y^2$ normalization.
The identity includes the case $a_i=0$; in that case the none-row entry is zero.
No negative exponent of a polynomial monomial is required in this calculation.

#### The determinant and its logarithmic derivatives belong to one degree

In [P.M08700 141–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L141-L168), the assumptions are the valuation bound for degree-one determinants at all $O$ in a family $\mathcal V$ and the membership equivalence
$$
g\in R_a\quad\Longleftrightarrow\quad
\iota(g)y^a\in O\quad\text{for all }O\in\mathcal V.
$$
The determinant bound says that $y^2\Delta_E(u)\in O$ whenever all coordinates of $u$ belong to $O$.
Indeed the valuation of the determinant is bounded by $v_O(y^{-2})$ and multiplication by $y^2$ cancels this bound.
Assume $M$ is algebraic over the field generated by $W_c$.
The field generated by the span has the same algebraicity consequence as the field generated by its original monomial generators.
The transcendence-basis extraction theorem therefore chooses a basis $\xi$ of $M/k$ among those monomial generators.
The existing basis $(y,z)$ supplies its cardinality $n+1$; reindex $\xi$ by the same option type.
Write
$$
\xi_i=\iota(g_i)y^{a_i},\qquad a_i\le c,\quad g_i\in R_{a_i}.
$$
Choose the dual derivation frame $\Delta$ for $\xi$.
The determinant $\Delta_E(\xi)$ is nonzero by frame comparison.
Every $\xi_i$ is nonzero by algebraic independence.
Define $J=y^2\Delta_E(\xi)$ and $A=1+\sum_i a_i$.
The determinant calculation gives $J=\iota(G)y^A$.
Also $J\ne0$ because $y$ and the determinant are nonzero.
Each $\xi_i$ is integral at all $O\in\mathcal V$, by the membership equivalence.
Thus $J$ is integral at all those valuations as well.
It follows that
$$
G^2\in R_{2A},\qquad G^2\ne0,
$$
using $J^2=\iota(G^2)y^{2A}$ and the reverse membership equivalence.
This immediately supplies a nonzero element at the target degree $2A$.
The bound on the degree follows from the sum of the $n+1$ exponents, each at most $c$.

For each coordinate $i$, replace $\xi_i$ by $J$ while keeping the other coordinates fixed.
The determinant transformation from $E$ to the dual frame $\Delta$ and the Cramer identity for the identity matrix give
$$
y^2\Delta_E(\xi[i\leftarrow J])=J\Delta_i J.
$$
The replaced tuple is again a tuple of monomials; its exponent family is $a$ with $a_i$ replaced by $A$.
Apply the determinant calculation to it, obtaining a coefficient $H_i\in K$.
Multiplication by $\xi_i$ adds the exponent $a_i$.
The exponent after this multiplication is
$$
a_i+1+\sum_l a[i\leftarrow A]_l=2A.
$$
This follows by splitting off the $i$th summand in the original sum and substituting the definition of $A$.
Therefore
$$
\xi_iJ\Delta_iJ=\iota(g_iH_i)y^{2A}.
$$
All entries of the replaced tuple are integral at every $O\in\mathcal V$, including $J$.
The same determinant integrality assertion and multiplication by $\xi_i$ show that $g_iH_i\in R_{2A}$.
Dividing by the earlier expression for $J^2$ gives
$$
\gamma_i=\frac{\xi_i\Delta_iJ}{J}=\iota(g_iH_i/G^2).
$$
The division is justified by $J\ne0$ and $G^2\ne0$.
Thus every $\gamma_i$ is the image of a ratio of two elements of the single space $R_{2A}$, not a ratio involving coefficients from different degrees.
These calculations are the proof in [P.M08700 170–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L170-L189).

#### Contradiction if the ratio field has insufficient transcendence degree

Let $S$ be the ratios of elements of $R_{2A}$ and suppose $K$ is not algebraic over $k(S)$.
The tower lemma w399479, [P.M08700 37–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L37-L44), shows that any coefficient field mapping compatibly to $k(S)$ has extension transcendence degree at least two in $M$.
Indeed $K/k(S)$ has positive transcendence degree, and so does $M/K$ because $y$ is transcendental.
The tower formula adds these two positive contributions.
By v224196 (lines 115–118), the field generated by $\gamma$ maps to $k(S)$ using the preceding inclusion of its generators in the image of $S$.
The field embedding is obtained by the equivalence with the image of the intermediate field under $\iota$.
Consequently
$$
2\le\operatorname{trdeg}_{k(\gamma)}M.
$$
The integer-relation input w246220 is the conclusion of the original theorem w059844 in P.M06180, specialized in P.M30658 6.
It provides integers $b_i$, not all zero, and an integer $s$ with
$\sum_i b_i\gamma_i=s$, and with $b_i=0$ at a prescribed index.
The choice of that index in v537254 matters.
There must be an index $i$ with $a_i>0$.
Otherwise every $\xi_i$ belongs to the image of $K$, and the none row of its $E$-derivation matrix would vanish.
That contradicts the nonzero determinant.
Prescribe this $i$ as the index at which the integer-relation coefficient is zero.
Choose another index $j$ with $b_j\ne0$.

Define the derivation
$$
\theta=\sum_l b_l\xi_l\Delta_l .
$$
It is a derivation over $k$ since derivations form an $M$-module.
Duality gives $\theta(\xi_l)/\xi_l=b_l$.
The integer relation gives $\theta(J)/J=s$.
All these denominators are nonzero.
Set
$$
Q=\prod_l\xi_l/J,\qquad X=\xi_i Q^{a_i},\qquad
r=b_i+a_i(\sum_l b_l-s).
$$
By the logarithmic derivative rules $\theta(X)/X=r$.
Apply v233583 to $\theta,\xi,b$, with the chosen nonzero index $j$ and sign parameter $r$.
Its valuation $O$ and uniformizer $\pi$ satisfy $v_O(X)\ge1$.
They also satisfy the determinant bound for tuples of elements of $O$ obtained in that lemma.

Consider the nonzero element $\xi_j^{a_i}\xi_i^{-a_j}$.
Its logarithmic derivative under $\theta$ is $a_i b_j-a_j b_i=a_i b_j\ne0$.
Thus its valuation is not one.
The powers of $y$ cancel in this expression, giving
$$
\xi_j^{a_i}\xi_i^{-a_j}
=\iota(g_j^{a_i}/g_i^{a_j}).
$$
Hence $O$ cannot contain the entire image of $K$.
If it did, this nonzero element and its inverse would both belong to $O$, forcing valuation one.
The valuation found by the logarithmic argument is therefore in the precise class where the lifted local section bound hc is applicable.

Use hc at positive degree $a_i$ with coefficient $g_i\in R_{a_i}$.
The weight used there is the constant $a_i$; its ceiling division at this degree equals one.
The local bound gives a tuple $u$ of elements of $O$ such that
$$
v_O\bigl(\xi_i y^{-2a_i}\pi^{a_i-1}\bigr)
\le v_O(\Delta_E(u))^{a_i}.
$$
Insert the determinant bound from v233583.
Write $L=\Delta_E(\xi)/\prod_l\xi_l$, which is nonzero.
The right side is at most $v_O(\pi)^{a_i}v_O(L)^{a_i}$.
The identity $y^{-2}=QL$ follows from $J=y^2\Delta_E(\xi)$.
Substitute this identity on the left.
Cancel $v_O(L)^{a_i}$ and $v_O(\pi)^{a_i-1}$, both positive.
Since $a_i>0$, the remaining bound is
$$
v_O(X)\le v_O(\pi)<1.
$$
This contradicts the earlier $v_O(X)\ge1$.
This is the exact sign contradiction in [P.M08700 190–223](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L190-L223).
It proves that $K$ is algebraic over $k(S)$.
Together with $G^2\in R_{2A}$ and the degree bound, v537254 returns a positive degree $m=2A$ at most $2(1+(n+1)c)$ with $R_m\ne 0$ and $K$ algebraic over the field generated over $k$ by ratios of sections of $R_m$.

#### Supplying the hypotheses for the weighted-section spaces

The final assembly [P.M26442 6–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26442.lean#L6-L14) sets $R_a=w608293(D,\mu,a)$.
The input w867926 supplies a family $\mathcal V$ and a distinguished relative discrete valuation ring $I$ with uniformizer $y^{-1}$.
It describes $W_c$ by integrality at every $O\in\mathcal V$ together with the bound $v_I(f)\le v_I(y)^c$.
At each of these valuations it also supplies the degree-one determinant bound used above.
For $g\in R_a$, the monomial $\iota(g)y^a$ belongs to $W_a$ by definition, giving integrality at every $O\in\mathcal V$.
Conversely assume that monomial is integral at every $O\in\mathcal V$.
Apply v447657 to choose a cutoff $h$ giving the missing bound at $I$.
The description then places the monomial in $W_h$.
Coefficient recovery v804236, using the transcendence of $y$, gives $g\in R_a$.
This proves both directions of the required membership equivalence, including the direction that has no original cutoff at $I$.

Because all weights $\mu(O)$ are positive, w605964 sends every section of positive degree $w$ to uniform level control at that degree.
The first part of w031809 sends this to the lifted local bound at all relative valuations of $M$ not containing the image of $K$, with twist factor $(y^2)^{-w}$ and constant weight $w$.
The integer relation w246220 supplies the relation in the proof, and the original adapted-basis theorem supplies the valuation comparison.
Apply v537254 with these inputs.
Its output is a positive degree, a nonzero section space and algebraicity of $K$ over the field generated by its ratios.
The last clause of the first conjunction in w605964 converts exactly those three properties into $L_m(D,\mu)$.
Thus w485410 follows with the stated bound, without assuming that the ratio field is already equal to $K$.
This is the input used in the box-degree theorem w018890.

See [the logarithmic derivative and valuation argument](../Edition/P/UniformPoints/L/LogDerivativesAndGradedCoefficients.lean#L13-L103),
[coefficient recovery and the determinant identity](../Edition/P/UniformPoints/L/LogDerivativesAndGradedCoefficients.lean#L106-L145),
[the graded section criterion](../Edition/P/UniformPoints/L/LogDerivativesAndGradedCoefficients.lean#L146-L228),
[the integer relation input](../Edition/P/UniformPoints/I/IntegerRelationCriterion.lean#L10-L12),
and [the weighted-section assembly](../Edition/P/UniformPoints/G/GradedValuationCriteriaAssembly.lean#L11-L19).

### The graded span growth input in one additional transcendental variable

The separate graded-growth input w329354, used in the dimension induction for the uniform section bound, is stated in [P.M61470 74–75](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L74-L75).
It is proved by v542752 in [P.M88647 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88647.lean#L15-L24).
This is a dimension lower bound for a truncated span of powers of a new variable, rather than the fixed-degree ratio-generation theorem w026154.
Both arguments use the section multiplication input w353355, but the new variable and the independent family constructed here are specific to w329354.
The fields form a characteristic-zero tower $k\subseteq K\subseteq M$ ([P.M91941 8–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91941.lean#L8-L9), [P.M61470 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L39-L41)).
The derivation frame on $M/k$ has the coordinate tuple of the frame on $K/k$ extended by one element $y$.
The field $M$ is generated by $y$ over $K$.
There is a fixed finite subset of $K$ such that $\mu(O)=1$ for each discrete valuation ring $O$ of $K$ over $k$ containing this subset (P.M61470 line 36, P.M32657 line 18).
We are given a positive-degree witness $L_l(D,\mu)$.
There is no hypothesis that all weights are positive in this graded-growth input.
Write $n$ for the cardinality of the coordinate index type $\sigma$.

#### The two kinds of coefficient needed for the new variable

The witness consists of a transcendence basis $u$ of $K/k$ and $g\ne0$ with $g,gu_i\in R_l$, where $R_j$ is the weighted section submodule.
The frame $D$ is the one dual to the original coordinates, not necessarily to $u$.
The section-properties theorem converts membership into adapted height control.
The inverse-height lemma low in P.M00395 15–19 then supplies control of $g$ with factor $H_u(O)^{-1}$ at degree $l$.
Here $H_u(O)$ is the maximum of one and the valuations of the coordinates of $u$.
The proof needs a nonzero coefficient in a degree congruent to one modulo $l$ as well as coefficients in degrees divisible by $l$.
These are obtained separately in [P.M00395 32–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00395.lean#L32-L49).

First use the frame-existence and comparison theorem w846000 at the basis $u$.
It supplies a dual frame $D'$ and the transformation law for determinants of the two frames.
The determinant $\Delta_D(u)$ is nonzero by the same theorem.
The local Jacobian input w931621 applied to $D'$ supplies, at each relevant valuation subring $O$, a tuple of elements of $O$ giving the lower determinant estimate.
In the original frame, the determinant transformation is multiplication by $\Delta_D(u)$.
Consequently the local estimate gives degree-one control for $\Delta_D(u)$ with factor $H_u(O)^{2n}$.
In obtaining the adapted version, the source invokes the clause of the control-assignment theorem passing from the local bound to the twisted bound.
The degree-one assertion does not require the original frame to be dual to $u$.
The determinant identity is what makes it available in the original frame.

The power rule w425095 gives control of $g^{2n}$ at degree $2nl$ with factor $H_u(O)^{-2n}$.
Multiply by the degree-one controlled determinant using w242624.
The new degree is $2nl+1$ and the two height factors cancel because $H_u(O)>0$.
The final scalar multiplication in line 39 is by one and converts the product factor into the constant function one.
Thus v280951 gives a nonzero coefficient $c$ at degree $lN+1$, with $N=2n$.
Its nonvanishing follows from that of $g$ and $\Delta_D(u)$.
The membership equivalence converts the adapted bound into $c\in R_{lN+1}$.
The residue class of this degree, not just the fact that $c$ is a nonzero section, is used twice below.
When $n=0$, the power is the zeroth power and the degree is still one.

Next let $x$ be any finite tuple of elements of $K$.
Every $x_i$ is algebraic over $k(u)$ since $u$ is a transcendence basis.
Apply w681056 to obtain $d_0\ne0$ and $L$ with
$$
v_O(d_0)H_x(O)\le H_u(O)^L
$$
for the relevant valuation subrings.
By the power rule, $g^L$ has degree $lL$ and factor $H_u(O)^{-L}$.
For every $a\in\{1\}\cup\operatorname{range}(x)$ we have $v_O(a)\le H_x(O)$.
The scalar multiplication rule therefore gives factor-one control of $d_0g^L a$ at degree $lL$:
$$
v_O(d_0a)H_u(O)^{-L}\le1 .
$$
This uses positivity of $H_u$ before dividing by its power.
For $a=1$ the bound uses the inclusion of one in the definition of height.
For a coordinate $a=x_i$ it uses the individual coordinate bound.
The common coefficient $d=d_0g^L$ is nonzero.
The lemma den allows $L=0$; it does not require a positive degree for these particular coefficients.
The assembly chooses $x$ to enumerate a finite generating set $S$ of $K$ over $k$.
It obtains $d,da\in R_{lL}$ for all $a\in S$.
These coefficients are needed to recover every element of the embedded field $K$, not just the rational subfield $k(u)$.

#### Truncated coefficient spans and the transcendental extension

The abstract lemma [P.M50417 11–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50417.lean#L11-L43) is stated for a family of submodules $R_a$ of $K$ over $k$ and an element $y$ of an extension field $M$.
In this lemma the coefficient family is not yet assumed to be given by valuation estimates.
Define the truncated submodule
$$
W_b=\operatorname{span}_k
\{\iota(h)y^a:0\le a\le b,\ h\in R_a\},
$$
where $\iota:K\to M$ is the field embedding.
This is w916319, and it agrees with v844034 in the weighted-section application.
The cutoff is on the exponent $a$; it does not put all coefficients in a single space $R_b$.
For a fixed $a$, the map $h\mapsto\iota(h)y^a$ is $k$-linear.
The image of $R_a$ under this map is finitely generated whenever $R_a$ is.
The finite supremum of these image submodules for $a\in\operatorname{Fin}(b+1)$ is finitely generated.
The span defining $W_b$ is contained in that supremum, by taking the witness exponent of each generator as the finite index.
Over a field the contained submodule is also finitely generated.
This is the proof of v704198, and no bound for its dimension is asserted at this stage.
The lemma v509008 embeds an individual monomial $\iota(h)y^a$ into $W_b$ whenever $h\in R_a$ and $a\le b$.

Assume now $R_aR_{a'}\subseteq R_{a+a'}$ and $1\in R_0$.
The product of two generators of $W_b$ and $W_{b'}$ is
$$
\iota(hh')y^{a+a'}.
$$
The coefficient belongs to $R_{a+a'}$ by the assumed product containment.
The exponent satisfies $a+a'\le b+b'$.
The span-product identity reduces the containment for the two submodules to these generator products.
Thus w204465 proves $W_bW_{b'}\subseteq W_{b+b'}$.
The lemma w857491 uses the unit and product containment to show
$$
R_a^r\subseteq R_{ar}.
$$
At $r=0$ the submodule power is the multiplicative unit submodule, contained in $R_0$ because it contains one.
For the successor, multiply the inclusion at $r$ by $R_a$ and apply the degree-addition rule.
The same reasoning applies to the family $W_b$, for which $1\in W_0$.
In fact one belongs to every $W_b$ by choosing exponent zero.
These unit inclusions will be needed when grouping products of the independent family.
The proof does not assume that $R_a$ itself is a nested filtration.

The element $y$ in the application is transcendental over $K$.
This follows by v159054, [P.M50417 13–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50417.lean#L13-L21), from algebraic independence of the option-indexed tuple consisting of $y$ and the original coordinates $z$.
Indeed $K$ is algebraic over the algebra generated by $z$, in the sense used in the source's restriction-of-scalars lemma.
If $y$ were algebraic over $K$, it would be algebraic over that coordinate algebra.
The embedding maps the coordinate algebra into the algebra of the image coordinates in $M$.
It is injective on that subalgebra by injectivity of the field embedding.
Transport of the algebraicity statement contradicts the independent option-coordinate condition.
Thus evaluation of one-variable polynomials over $K$ at $y$ is injective.
This is used in the lower bound below to establish linear independence over $K$ of selected powers of $y$.

#### Generating the extension by ratios

The theorem w907786, [P.M50417 45–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M50417.lean#L45-L125), assumes $l>0$, the independent tuple $u$ over $k$, and the nonzero coefficients $g,c,d$ just described.
It also assumes $K(y)=M$ and transcendence of $y$ over $K$.
Every $R_a$ is finitely generated over $k$, $1\in R_0$ and $R_a R_b\subseteq R_{a+b}$.
The degree data are $g,gu_i\in R_l$, $c\in R_{lN+1}$ and $d,da\in R_{lL}$ for $a\in S$, where $k(S)=K$.
Choose $J=\max(lN+1,L)$.
The first entry of the maximum is positive, so $J>0$.
Set $B=2lJ$ and let $F$ denote the intermediate field of $M/k$ generated by ratios of elements of $W_B$.
For any $a,b\le lJ$ and coefficients $h\in R_a,h'\in R_b$, the ratio
$$
\frac{\iota(h)y^a}{\iota(h')y^b}
$$
belongs to $F$ because both monomials belong to $W_B$.
The statement about membership includes the source's convention for zero denominators.
When actually cancelling a denominator, the proof verifies nonvanishing.
In particular $y\ne0$ because it is transcendental.
For $a\in S$, use the coefficients $da$ and $d$ at the same degree $lL\le lJ$.
The quotient of the corresponding monomials equals $\iota(a)$ after cancelling $y^{lL}$ and $\iota(d)$.
Thus the inverse image of $F$ in $K$ contains $S$.
The generation hypothesis on $S$ shows that $F$ contains $\iota(K)$.

The positive integer $l$ implies $J\le lJ$.
Hence $lN+1\le lJ$, as does $lN$.
The coefficient $g^N$ belongs to $R_{lN}$ by the power containment.
The ratio of the monomials with coefficients $c$ and $g^N$ is in $F$:
$$
\frac{\iota(c)y^{lN+1}}{\iota(g^N)y^{lN}}.
$$
Multiply it by $\iota(g^N/c)$, which belongs to $F$ because the entire image of $K$ does.
The product equals $y$ using nonvanishing of $c$, $g$ and $y$.
The degree difference of one recovers $y$. For $l>1$, the same argument with a difference of $l$ would only recover $y^l$.
Since $K(y)=M$, the field $F$ is top.
This proves the generation part for the single cutoff $2lJ$.

#### The independent monomials used in the dimension estimate

For a positive integer $i$ the second conclusion of w907786 is
$$
l(iJ)^{n+1}\le (n+1)!\dim_k W_B^i .
$$
The exponent $i$ denotes a submodule power under multiplication, rather than a direct sum of $i$ copies.
The source chooses the finite antidiagonal $T$ of finitely supported natural exponent families on $\operatorname{Option}(\operatorname{Option}(\sigma))$ with total degree $Ji$.
Write its coordinates as $\alpha_0,\alpha_1,\alpha_j'$ for the outer none, the inner none, and the two successive some cases.
The source obtains the identity
$$
\alpha_0+\alpha_1+\sum_j\alpha_j'=Ji.
$$
The index type has $n+2$ elements, not $n+1$.
The outer none coordinate represents padding by one; the inner none coordinate represents $g y^l$.
The other coordinates represent $gu_j y^l$.
This distinction permits all families of fixed total degree to be used, even though the monomials of actual degree below the cutoff have varying degrees in $y$.

The evaluated multivariable monomials $u^\eta$ are linearly independent over $k$, because algebraic independence makes the evaluation map injective on the polynomial monomial basis.
Independently, the one-variable monomial basis over $K$ stays linearly independent after evaluation at the transcendental $y$.
Restrict it to exponents
$$
(lN+1)r+ls,\qquad 0\le r<l,\ s\ge0 .
$$
This indexing map from $\operatorname{Fin}(l)\times\mathbb N$ is injective.
Equality of two exponents modulo $l$ gives equality of the residues $r$, since $lN+1\equiv1\bmod l$.
Subtracting the common first summand then gives $ls=ls'$.
Positivity of $l$ gives equality of $s$ and $s'$.
Multiplying each selected power by the nonzero coefficient $c^r g^s$ preserves linear independence over $K$.
The source implements this operation by units constructed from those coefficients.
The resulting family over $K$ is
$$
\iota(c^r g^s)y^{(lN+1)r+ls}.
$$
Combining it with the independent family over $k$ gives the products
$$
\iota(u^\eta c^r g^s)y^{(lN+1)r+ls}
$$
as a linearly independent family over $k$.
The scalar-tower independence theorem is the justification for this product construction.

For a pair $(r,\alpha)\in\operatorname{Fin}(l)\times T$, set
$s=\alpha_1+\sum_j\alpha_j'$ and $\eta_j=\alpha_j'$.
The map to $(\eta,r,s)$ is injective.
Indeed $\eta$ determines each of the $\alpha_j'$, and $s$ then determines $\alpha_1$.
The total-degree identity determines the remaining $\alpha_0$.
The coordinate equality therefore determines the entire finitely supported function.
This is the restriction of the independent product family used in lines 84–92.
Equivalently, define the field elements
$$
v_0=1,\quad v_1=\iota(g)y^l,\quad
v_j'=\iota(gu_j)y^l .
$$
The chosen family is
$$
Q_{r,\alpha}=\iota(c^r)y^{(lN+1)r}\prod_o v_o^{\alpha_o}.
$$
Expanding the product over the two option types gives precisely the independent product family at $(\eta,r,s)$.
The source checks this equality with the finite product of powers of $g$, the monomial evaluation formula and the exponent sum.
Thus all the $Q_{r,\alpha}$ are linearly independent over $k$.

#### Placing every independent element in the prescribed power

It remains to verify that these elements belong to $W_B^i$; independence alone would not bound its dimension.
Each $v_o$ belongs to $W_l$.
For the two nonconstant types this uses membership of $g$ and $gu_j$ in $R_l$.
For the outer none type it uses $1\in W_l$.
For a finite subset of the option index type, the product of the corresponding powers belongs to $W_l$ raised to the sum of those exponents.
The source proves this by induction on the finite subset, with the empty product in the zeroth submodule power.
Multiplying the next factor adds its exponent by the power-product rule.
For the entire index type, the sum is $Ji$, so the product belongs to $W_l^{Ji}$.

By the coefficient power lemma, $c^r\in R_{(lN+1)r}$.
The bound $r<l$ and the choice $lN+1\le J$ give $(lN+1)r\le lJ$.
Thus the prefactor $\iota(c^r)y^{(lN+1)r}$ belongs to $W_{lJ}$.
We also have $W_l^J\subseteq W_{lJ}$, using the graded product and the unit.
Since $i>0$, write $i=i'+1$.
Split $W_l^{Ji}$ into one factor $W_l^J$ and $i'$ further factors of that same submodule power.
The first factor combines with the prefactor in $W_{lJ}$:
$$
W_{lJ}W_l^J\subseteq W_{lJ}W_{lJ}\subseteq W_{2lJ}.
$$
Each further factor belongs to $W_{2lJ}$ as well, because $W_l^J\subseteq W_{lJ}$ and multiplying by one in $W_{lJ}$ gives the same element.
Taking the product of these inclusions puts $Q_{r,\alpha}$ in $W_{2lJ}^{i'+1}$.
This is the grouping in lines 106–114.
It explains both the factor two in the cutoff and why the hypothesis $i>0$ is used in the containment proof.

The finitely generated submodules $W_B$ have finitely generated powers.
Consequently finite-rank monotonicity applies to the span of the independent family contained in $W_B^i$.
The rank of the independent span equals the cardinality of its finite index set.
That cardinality is
$$
l|T|=l\binom{Ji+n+1}{n+1}.
$$
The antidiagonal formula counts nonnegative integer families of total degree $Ji$ on $n+2$ indices.
The source first obtains the binomial coefficient with the complementary lower argument and then uses symmetry.
Multiplication by $(n+1)!$ converts the binomial expression into $l$ times the ascending factorial starting at $Ji+1$ and of length $n+1$.
Every factor in that ascending factorial is at least $Ji$.
Hence it is at least $(Ji)^{n+1}$.
This gives exactly the required lower bound with no asymptotic limit and no assertion that the independent family exhausts the power submodule.
The estimate holds for every positive $i$ using the same $J$.

#### Returning to the weighted-section statement

In [P.M88647 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88647.lean#L15-L24), the original finite-generation assumption on the derivation frame provides the finite set $S$ of generators of $K/k$.
The weight condition w049370 gives finite generation of each $R_a$ through w605964.
The same input identifies members of the section spaces with the adapted bounds, so the coefficients obtained by v280951 and den belong to the required degrees.
The first and second projections of the statement are handled separately:
the finite-generation and product properties for all truncated spans follow from v704198 and w204465;
the generating-ratio and dimension-growth conclusions follow from w907786.
For the latter theorem, the transcendence of $y$ over $K$ comes from the independence of the extended derivation frame via v159054.
The extension-field generation $K(y)=M$ is supplied by the quantifier interface w189009.
The algebraic independence used for the coefficient monomials is that of the witness basis $u$, by the first component of its transcendence-basis condition.
These are distinct uses of the original and witness bases.
The finite generating set $S$ is enumerated by its subtype when invoking den.
Membership in its range is converted back to membership in $S$ in the final line of the proof.
Thus the lemma applies with $N=2n$ and the same witness degree $l$.
This proves the entire graded-span input w329354, including the finite-generation and product assertions, not only the rank inequality.
The output is subsequently used as a named input of the graded-section and dimension-growth assemblies.

See [the controlled coefficients](../Edition/P/UniformPoints/W/WeightedControlAndCommonDenominators.lean#L37-L54),
[the truncated span and growth proof](../Edition/P/UniformPoints/G/GradedPowerSpansAndDimensionGrowth.lean#L17-L131),
and [the weighted-section assembly](../Edition/P/UniformPoints/W/WeightedSectionProductsAndGrowth.lean#L20-L29).

### From large vanishing order to a box over an intermediate field

The box input used by the dimension induction is the conclusion of P.M29800, not an assertion that an arbitrary submodule contains a box.
Its proof uses the counting and descent assembly in P.M08380.
We keep the two applications of that assembly separate: one concerns products of two submodules, and the other gives the rank estimate needed in the induction.
Throughout this passage, powers of submodules are products of submodules, not sets of elementwise powers.
The fields in each application have the algebra structures and scalar towers in the original declarations.
In the descent, $k$ has characteristic zero, $K/k$ is finitely generated and $k$ is relatively algebraically closed in $K$.

#### The Taylor and box predicates

The definitions used below are in [P.M32806, lines 11–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L11-L27).
Their reading counterparts are in [TaylorExpansionBoxesAndVanishingOrders](../Edition/P/AdditionalResults/T/TaylorExpansionBoxesAndVanishingOrders.lean#L17-L68).

The Taylor frame in w169058 extends the dual derivation frame by the map from the coefficient field to its formal power series ring.
Its constant coefficient on an element $c$ is $c$ itself.
For a derivation $D_i$, its coefficient at $\alpha$ on $D_i c$ is the coefficient at $\alpha+e_i$ on $c$, multiplied by $\alpha_i+1$.
The derivation and Taylor data are part of the witnesses in the definitions; they are not chosen independently of the field extension.
The Taylor existence and tensor-zero input w785269 in [P.M32806 36–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L36-L37) also identifies the Taylor image of the $i$th frame element with its constant term plus $X_i$.
For a finite sum with coefficients in the larger field, the vanishing of its Taylor series is compared to vanishing of the corresponding tensor sum.

For a submodule $U$ over $k$ in $K$ and a Taylor frame over $F$, the filtered series set w380327 consists of finite sums
$$
\sum_{\ell} C(u_\ell)\,\operatorname{map}_{F\to K}(\tau(c_\ell)),
\qquad u_\ell\in U,\quad c_\ell\in F.
$$
Here $C$ is the constant-series map and $\tau$ is the Taylor map.
The index type and the tuples in a representation may depend on the series.
The definition is not a claim that every power series whose coefficients lie in $U$ belongs to this set.

The predicate Box in lines 18–19 asks for a finite Taylor frame, a positive integral weight on every variable, and a multi-index $\gamma$ with every coordinate equal to $N$.
It also asks for a series in the filtered set whose coefficient at $\gamma$ is nonzero.
For every other exponent in its nonzero support, the weighted degree is strictly greater than the weighted degree of $\gamma$.
Thus the box witness is a uniquely least weighted term with the prescribed diagonal exponent.
It does not assert that all monomials in a geometric box occur in one series.
The choice of weights in this predicate is existential.

The order bound w993584 has a different form.
For every positive $j$, it bounds the order of each nonzero filtered series for $U^j$ by $Tj$.
The zero series is excluded from this estimate.
The set w047340 consists of the least nonzero exponents of such series in the degree-lexicographic order.
It is this set of exponents, rather than the entire support of every series, that will be counted.
The number v857391 is the dimension over $F$ of the $F$-span of the given submodule.

The high-order algebraicity predicate w163397 is an implication about algebra maps.
For every pair of the indicated $k$-algebra maps $x:K\to L$ and $f:F\to L$, assume the following vanishing conditions.
For every positive $j$, every filtered sum from $U^j$ of order at least $aj$ has its corresponding sum of products under $x$ and $f$ equal to zero.
Then each $f(c)$, for $c\in F$, is algebraic over the field range of $x$.
The condition is quantified over all those finite sums and all positive powers.
It is not a pointwise assertion about the algebraicity of individual Taylor coefficients.
In the assembly below this predicate is obtained by descent, and then used to obtain an ideal-generation statement.

Finally w194778 says that the field generated over $k$ by ratios of elements of $U$ is $K$.
The applications below assume $U\ne0$ separately or deduce it in positive transcendence degree. If $K=k$, even the empty set of ratios generates $K$ over $k$.
It is transported through the positive powers and products below.

#### Elementary bounds and stability under products

The integer estimate w914628 is proved in [P.M08380, lines 10–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L10-L19).
Its hypotheses on natural numbers are
$$
A^{q+1}\le cI,\qquad B+1\le MA,\qquad cM^q\le\kappa,\qquad 0<\kappa<A.
$$
The conclusion supplies $N$ with
$$
N(B+1)^q<I,\qquad A\le 2\kappa N.
$$
The witness in the proof is the natural quotient $N=(A-1)/\kappa$.
The hypotheses give $N>0$ and the quotient inequalities
$$
N\kappa\le A-1<\kappa(N+1).
$$
Suppose that the required strict bound on $I$ fails.
Then $I\le N(B+1)^q$.
Multiplication by $c$ and the bound on $B+1$ give
$$
cI\le cN(MA)^q=N(cM^q)A^q.
$$
Using $cM^q\le\kappa$ bounds the last expression by $N\kappa A^q$.
The quotient inequality and $A>0$ make this strictly smaller than $A^{q+1}$.
This contradicts the first hypothesis.
For the second desired bound, $A-1<\kappa(N+1)$ implies $A\le\kappa(N+1)$.
Since $N>0$, one has $N+1\le2N$.
Combining these gives $A\le2\kappa N$.
Both the strict inequality and the factor two are needed in the subsequent box extraction.

The finite transcendence basis lemma w385291 in [P.M08380, lines 22–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L22-L25) supplies a basis indexed by a finite initial segment.
Its size equals the transcendence degree of the finitely generated field.
This lets the proof replace the number of Taylor variables by the corresponding natural number.
The same lemma is used again after passing to the intermediate field.

The ratio preservation argument w829455 in [lines 26–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L26-L28) assumes $U\ne0$ and that ratios from $U'$ generate.
Choose a nonzero $u\in U$.
For each pair $a,b\in U'$, both $ua$ and $ub$ belong to $UU'$.
The identity $ua/ub=a/b$ follows by cancelling the nonzero multiplier.
It also holds for the totalized field division used in the original statement.
Thus the field generated by ratios from $UU'$ contains the generating ratios from $U'$.
The power version w752021 in lines 29–32 uses this result with $U^{j-1}$ and $U$ for $j>0$.
The first factor is nonzero, as follows from the nonzero submodule and the rules for powers.
Consequently the positive power retains the ratio-generation property.
There is no corresponding assertion here about arbitrary submodules without the ratio hypothesis.

The membership lemmas w516983, w751369, w370546 and w637111 occupy [P.M08380, lines 35–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L35-L55).
The first reindexes a finite representation of a filtered series by a finite initial segment.
The constant-series case uses a singleton representation with Taylor coefficient $1$.
For the multiplication case, choose the two finite representations from the two membership hypotheses.
Expanding their product gives a sum indexed by pairs of indices.
The constant coefficient factors are products $u_i u'_j$ of the two submodule elements.
They therefore belong to the product submodule.
The Taylor factors combine by multiplicativity of the Taylor map and of the coefficient map.
The resulting representation establishes membership in the filtered set for the product.
The power lemma proceeds by induction.
The zeroth power is the constant series $1$, which is admitted by the unit submodule.
The successor step uses the product membership just proved.
In particular these arguments concern membership, not the order of the resulting product.

The order estimate is used separately by w431664 in [lines 57–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L57-L60).
A member of the leading-exponent set has a witnessing nonzero series.
For a degree-lexicographically least exponent of that series, its degree agrees with the order.
Applying the assumed order bound gives $\deg\gamma\le Tj$ for every leading exponent of the filtered set for $U^j$.
The exponents of bounded total degree in finitely many variables form a finite set.
Hence the leading-exponent set under consideration is finite.
This is the finiteness argument required when using the eventual counting inequality.

The span comparison w095269 in lines 62–63 identifies
$$
\operatorname{span}_F(U^j)=\bigl(\operatorname{span}_F U\bigr)^j.
$$
It uses the span-of-powers and scalar-tower span identities.
Taking dimensions consequently converts the growth-rate numbers in the Taylor predicates into dimensions of powers of an $F$-submodule.

These auxiliary results correspond to [PowerSeriesBoxBoundAssembly, lines 16–69](../Edition/P/AdditionalResults/P/PowerSeriesBoxBoundAssembly.lean#L16-L69).

#### The counting argument over a positive-dimensional coefficient field

The auxiliary lemma low is in [P.M08380, lines 65–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L65-L95).
Write
$$
G(n_0)=n_0!\,(2\cdot3^{n_0})(2\cdot2^{n_0}\cdot3+1)^{n_0}.
$$
This is the constant w488808 in the source.
The hypotheses include $n\le n_0$, $q+1\le n_0$, and $\operatorname{trdeg}_F K\le n_0$.
There are $q+1$ Taylor variables over $F$.
The submodule $U$ is finitely generated, nonzero, and satisfies ratio generation.
The high-order algebraicity predicate holds for $a>0$, and the order bound holds with $T=2\cdot2^n a$.
The desired output is a positive exponent $e$, a box of size $N$ for $U^e$ over $F$, and
$$
ae\le3n_0(2G(n_0))N.
$$

The ideal-generation input w823793 is stated in [P.M32806, lines 55–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L55-L56).
Applied to the high-order algebraicity assumption, it gives a positive $j_1$, a finite family $S$ of series for $U^{j_1}$, and a natural number $N_1$.
Every series in the family has order at least $aj_1$.
The ideal generated by the family contains the pure powers $X_i^{N_1}$ for all Taylor variables.
This supplies precisely the high-order and ideal hypotheses of the counting statement.
The proof does not replace this input by an independent dimension estimate.

Put $V=\operatorname{span}_F(U^{j_1})$.
Finite generation passes from $U$ to its positive power and then to this span.
The submodule $V$ is nonzero since $U$ is nonzero.
The growth input w771207 in [P.M32806, lines 41–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L41-L42) gives frequently, for $j$ tending to infinity,
$$
\dim_F V^{3j}\le2\cdot3^{n_0}\dim_F V^j.
$$
Here the upper transcendence-degree hypothesis permits the exponent $n_0$ in the bound.
The counting input w171515 in [lines 57–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L57-L59) gives an eventual inequality, conditional on finiteness of the indicated leading-exponent set.
For this input, ratio generation and nonzeroness have passed to $U^{j_1}$.
The high-order family and the pure powers in its ideal were provided by w823793.
The proof intersects this eventual condition with the eventual inequality $j>G(n_0)$ and the frequent growth bound.
Thus it obtains a single $j$ for which all three statements hold.
In particular $j$ is positive.
It is important that the growth bound is only needed frequently; it is not strengthened to a bound for every large $j$.

For this $j$, set
$$
A=aj_1j,\qquad B=2\cdot2^n a\bigl(j_1(3j)\bigr).
$$
Let $I$ be the finite cardinality of the leading-exponent set for $(U^{j_1})^{3j}$.
The upper order bound and w431664 bound the degree of each of these exponents by $B$.
They also establish the finiteness condition for the counting input.
Let $R=\dim_F V^j$.
The nonzero finitely generated submodule $V^j$ has $R>0$.
The span comparison above and the counting estimate yield
$$
R\binom{A+q}{q+1}\le I\dim_F V^{3j}.
$$
Using the frequent growth inequality bounds the right-hand side by $I(2\cdot3^{n_0})R$.
Cancelling the positive $R$ gives
$$
\binom{A+q}{q+1}\le I(2\cdot3^{n_0}).
$$
The rising-factorial identity, together with the bound of its factors below by $A$, implies
$$
A^{q+1}\le(q+1)!\binom{A+q}{q+1}.
$$
As $q+1\le n_0$, the factorial is bounded by $n_0!$.
It follows that $A^{q+1}\le cI$ for $c=n_0!(2\cdot3^{n_0})$.

Now put $M=2\cdot2^{n_0}\cdot3+1$ and $\kappa=G(n_0)$.
The definitions of $A,B$, the positivity of $A$, and $n\le n_0$ give $B+1\le MA$.
The bound on the number of variables gives $cM^q\le\kappa$.
The chosen $j$ satisfies $\kappa<j\le A$ because $a$ and $j_1$ are positive.
Also $\kappa>0$ from its definition.
These verify every hypothesis of w914628.
That integer lemma gives $N$ with
$$
N(B+1)^q<I,\qquad A\le2G(n_0)N.
$$

The leading-exponent-to-box input w920300 in [P.M32806, lines 43–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L43-L44) now applies.
There are $q+1$ variables, so its exponent for the counting bound is exactly $q$.
The degree bound is $B$, and the strict cardinality inequality has just been obtained.
The submodule to which the input is applied is $(U^{j_1})^{3j}$.
Its power of exponent $q+1$ therefore has the required box over $F$.
Take $e=j_1(3j)(q+1)$, which is positive.
The power identities identify this submodule with $U^e$.
The second bound from the integer lemma gives
$$
ae=3(q+1)A\le3n_0(2G(n_0))N.
$$
This proves the two conclusions of low with the same $N$.

#### The product-submodule assembly

The declaration w791373 in [P.M08380, lines 97–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L97-L133) uses low after a field descent.
Here $n=\operatorname{trdeg}_k K\le n_0$, and the submodules $U,B_0$ are finitely generated.
The second submodule is nonzero and its ratios generate $K$.
The natural numbers $b,i$ are positive and $b^n<\dim_k U$.
Choose the finite transcendence basis of size $n$ and its self-field Taylor frame using the earlier frame inputs.
The first part of w453838 in [P.M32806, lines 45–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L45-L47) gives a nonzero filtered series $s$ for $U$ of order at least $b$.
Choose a nonzero $\beta\in B_0$.
The series $s^i C(\beta)$ is nonzero, using the field power series ring and the nonzero factors.
Its membership in the filtered set for $U^iB_0$ follows from the constant, power and product lemmas.
The order rules for products and powers give order at least $bi$.
Thus the hypothesis needed for the last part of w453838 holds for the product submodule.

Apply that part with multiplier $2^n$.
It produces $j>0$, a number $a$ satisfying $bij\le2^na$, an order witness at least $2^na$, and the upper order bound with constant $2\cdot2^na$ on powers of $(U^iB_0)^j$.
In particular $a>0$ follows from $b,i,j>0$.
The order witness is the input to w250492 in [P.M32806, lines 53–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L53-L54).
That descent theorem supplies a non-bottom intermediate field $F$ relatively algebraically closed in $K$.
It transports the high-order algebraicity predicate and the upper order bound to Taylor frames over $F$.
These are the actual hypotheses used in low; no additional property of the descended field is presumed.

The intermediate field is finitely generated over $k$ by the field-generation input w642101 in [P.M86264 44–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86264.lean#L44-L50).
Its finite transcendence basis cannot have size zero.
Otherwise $F/k$ is algebraic, and relative algebraic closedness of $k$ in $K$ forces $F$ to be bottom, contrary to the descent output.
Write its size as $q+1$.
The transcendence-degree tower formula bounds $q+1$ and $\operatorname{trdeg}_F K$ by $n_0$.
Choose the corresponding Taylor frame over $F$.
The rank hypothesis implies $U\ne0$, so $U^i$ is nonzero.
Ratio generation for $B_0$ therefore passes to $U^iB_0$ and to its positive $j$th power.
Finite generation and nonzeroness also pass to that power.
Hence low applies to $(U^iB_0)^j$ and yields $j'>0$, a box of size $N$, and $aj'\le3n_0(2G(n_0))N$.
Putting $e=jj'$ gives the box for $(U^iB_0)^e$ over the same intermediate field.
Multiplying the inequality $bij\le2^na$ by $j'$ gives
$$
bie\le2^{n_0}\bigl(3n_0(2G(n_0))\bigr)N.
$$
This is the uniform product-submodule bound with the constant supplied by w791373.
The argument uses the given generating submodule $B_0$; it does not assume $U$ itself generates by ratios.

The counting argument and this application correspond to [PowerSeriesBoxBoundAssembly, lines 71–139](../Edition/P/AdditionalResults/P/PowerSeriesBoxBoundAssembly.lean#L71-L139).

#### The intermediate-field box estimate used in dimension induction

The next application uses the separate numerical and rank lemmas in [P.M81389, lines 24–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81389.lean#L24-L45).

The rank lemma v224196 assumes that the finitely generated submodule $U$ generates by ratios and that $K/k$ is not algebraic.
If $\dim_k U\le1$, all elements of $U$ are scalar multiples of a single element $v$.
When $v=0$, all ratios are zero.
When $v\ne0$, cancellation of $v$ places each ratio in the image of $k$.
In both cases the ratios lie in the relative algebraic closure of $k$ in $K$.
Since these ratios generate the whole field, the relative algebraic closure must then be the whole field.
This contradicts the nonalgebraicity hypothesis.
Therefore $1<\dim_k U$.

The numerical lemma v952775 compares the constant in low to the exponential bound needed later.
Using $n\le2^n$ gives $n!\le(2^n)^n$.
The factor $2\cdot2^n\cdot3+1$ is bounded by $2^3\cdot2^n$.
Bounding $3n$ by $2^2\cdot2^n$ and $3^n$ by $(2^2)^n$ gives
$$
2\cdot2^n\bigl(3n(2G(n))\bigr)\le2^{2n^2+7n+5}\le2^{2(n+2)^2}.
$$
The last comparison is an inequality between the exponents.
The constant comparison is independent of the field and the box witness.
These lemmas are read in [AlgebraicBaseChangeAndDimension, lines 29–50](../Edition/P/UniformPoints/A/AlgebraicBaseChangeAndDimension.lean#L29-L50).

The actual intermediate-field extraction w177010 is in [P.M29800, lines 8–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29800.lean#L8-L32).
Its interface w310173 is stated in [P.M61470, lines 114–115](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L114-L115).
Now $n=\operatorname{trdeg}_k K>0$, $U$ is finitely generated over $k$ and $U$ itself satisfies the ratio-generation condition.
The field extension is not algebraic since its transcendence degree is positive.
The rank lemma gives $\dim_k U>1$, so $U\ne0$.
The starting order parameter can consequently be taken to be $b=1$.
Indeed $1^n<\dim_k U$, and w453838 supplies the initial nonzero series of order at least one.
Its last part with multiplier $2^n$ gives a positive $j$, a positive $a$, $j\le2^na$, a high-order witness, and the order bound for $U^j$.
Set $T=2\cdot2^na$.
The descent input gives the non-bottom relatively algebraically closed intermediate field $F$ and the transferred predicates.
As in the preceding application, finite generation and the relative algebraic closedness assumption on $k$ ensure a positive number $q+1$ of Taylor variables over $F$.
The tower formula bounds this number and $\operatorname{trdeg}_F K$ by $n$.
The positive power $U^j$ retains finite generation, nonzeroness and ratio generation.
Using low with $n_0=n$ gives a positive $j'$, a box of size $N$ for $U^{jj'}$ over $F$, and
$$
aj'\le3n(2G(n))N.
$$
Multiplication by $2\cdot2^n$ and the numerical lemma yield
$$
Tj'\le2^{2(n+2)^2}N.
$$

There is an additional rank conclusion in w177010 that is not supplied by low alone.
The input w554657 in [P.M61470, lines 111–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L111-L113) converts the self-field order bound for $U^j$ into w915899.
In the notation of that predicate, for every intermediate field $E$ with $\operatorname{trdeg}_k E=d$, and every positive $h$, the result is
$$
\dim_k (U^j)^h\le(Th+1)^d\dim_E\operatorname{span}_E((U^j)^h).
$$
The intermediate field $E$ in this universal rank estimate is not restricted to the field $F$ obtained in the descent.
The proof applies the rank-transfer input to the self-field order bound supplied before descent.
It does not derive the rank estimate from the existence of the final box.
It retains the first exponent $j$ and the second exponent $j'$ as separate witnesses.
The box is for $U^{jj'}$, whereas the universal rank estimate is for powers of $U^j$.
Together with $Tj'\le2^{2(n+2)^2}N$, these are the simultaneous conclusions required by the later dimension induction.

See [IntermediateFieldBoxEstimate, lines 13–37](../Edition/P/UniformPoints/I/IntermediateFieldBoxEstimate.lean#L13-L37) and [WeightedSectionBoundsByDimension, lines 116–120](../Edition/P/UniformPoints/W/WeightedSectionBoundsByDimension.lean#L116-L120).
The Taylor existence, high-order descent, ideal generation, counting, leading-exponent-to-box and rank-transfer results above are used as the declared inputs to this assembly.
Their proofs are not replaced by the estimates in this passage.

### Why the height-space estimate produces a bounded relation

The relation lemma in the last part of the bounded-presentation argument, [P.M86469 23–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L23-L50) (original `w793289`), is not just a count of monomials in the dependent tuple. Its length can be smaller than the transcendence degree of the ambient field, so the proof first supplements it by independent coordinates.

**Choosing a complement.** The helper [P.M75217 32–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L32-L54) (original `v072991`) applies to a finite field-generating tuple $x$ of $K/k$, a dependent tuple $l$ of length $t$, and $n=\operatorname{trdeg}_k K$. Put $R_0=k[l]$, the subalgebra rather than its fraction field. The algebra generated by $x$ over $R_0$ has $K$ algebraic over it since the field generated by $x$ over $k$ is all of $K$. Choose a transcendence basis $y$ over $R_0$ from the coordinates of $x$, of size $m$. Its independence over $k$ gives $m\le n$.
If $t+m\le n$, then the concatenated tuple $(l,y)$ has at most $n$ entries and $K$ is algebraic over the subalgebra it generates. The criterion for an algebraically spanning finite tuple of size at most the transcendence degree makes $(l,y)$ independent. Its subtuple $l$ would be independent, a contradiction. Hence the source obtains $r=n+1-m\le t$, and in particular $t+m\ge n+1$. The complement lies in the original field-generating tuple $x$; arbitrary new coordinates with unbounded height would not suffice.

**Box independence and the product family.** In [P.M75217 7–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L7-L17), the lemma `box` proves that the monomials with all exponents at most $e$ in a tuple of length $t$ are linearly independent if no nonzero polynomial of total degree at most $te$ vanishes there. A linear relation would define such a polynomial; its coefficients are the given linear-combination scalars because distinct exponent functions map injectively to distinct monomials. For the independent tuple $y$ this applies for every $e$, now over $R_0$. Products of the independent monomials in $l$ over $k$ and those in $y$ over $R_0$ are independent over $k$: regard the first family as elements of $R_0$ and use linear independence of scalar products, as in the auxiliary [P.M75217 23–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L23-L30).

**Clearing all denominators with one scalar.** Let $\phi\ne0$ satisfy $H(k,z,c,\phi)$ and the same height bound for every $\phi l_i$ and $\phi x_j$. For any coordinate $w$ in one of these tuples and $0\le a\le e$, the identity $\phi^e w^a=\phi^{e-a}(\phi w)^a$ yields a bound at exponent $ce$. Thus for $|\tau|\le s_0$ the auxiliary lemma [P.M86469 16–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L16-L22) gives
$$
H\left(k,z,s_0ce,\left(\prod_{i\in\tau}\phi^e\right)\prod_{i\in\tau}w_i^{a_i}\right).
$$
The scalar multiplier is independent of the exponents $a_i$, so multiplying the entire independent family by it preserves independence. Apply this to $l$ and $y$ separately, using $t\le s+1$ and $m\le n\le s$. The product family then has height exponent at most $2(s+1)ce$.

**The numerical contradiction.** Put
$$
B=2(s+1)c+c's+1,\qquad e=sB^s.
$$
Suppose there were no nonzero relation of degree at most $(s+1)e$ vanishing at $l$. The first box is independent because its monomials have total degree at most $te\le(s+1)e$. The second box and the product construction give $(e+1)^{t+m}$ independent elements at the common height exponent. The trace-space estimate gives
$$
(e+1)^{n+1}\le (e+1)^{t+m}
\le s\bigl(2(s+1)ce+c's+1\bigr)^n.
$$
The quantity in parentheses is at most $B(e+1)$, since all factors are nonnegative. Cancel the positive factor $(e+1)^n$ and use $1\le B$ and $n\le s$:
$$
e+1\le sB^n\le sB^s=e.
$$
This is impossible. Therefore the desired polynomial exists with the exact degree bound $(s+1)sB^s$. The proof does not require the dependent tuple to have length $n+1$; the independent complement is what recovers the extra exponent in the dimension comparison. The [reading dependence lemma](../Edition/P/UniformPoints/B/BoundedAlgebraicDependence.lean#L28-L55) calls the [reading complement and box lemmas](../Edition/P/UniformPoints/D/DependentElementsRelationDegree.lean#L13-L60) for this purpose.

### Why the minimal-polynomial coefficient estimate is uniform in the valuation

The estimate used in the trace-space argument is itself a valuation-extension argument in [P.M82018 40–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L40-L76), rather than a choice of a single extension of a valuation. Write $F_0=k(z)$, suppose $[K:F_0]$ is finite, and retain the height predicate above.

**The integral-coefficient criterion.** In original `w315074`, for a subfield $F\subseteq K$ and a valuation subring $O$ of $K$, assume that $a$ lies in every valuation subring $V$ of $K$ containing the image of $O\cap F$. Then $a$ is integral over $O\cap F$. Indeed, if it were not, the integral closure of $O\cap F$ in $K$ would not contain $a$. The separation theorem for an integrally closed subring gives a valuation subring $V$ containing that integral closure but not $a$. This $V$ contains the required base ring, a contradiction. Since $O\cap F$ is a valuation subring of $F$, its fraction field is $F$ and it is integrally closed. The source compares the minimal polynomial of the integral element over the ring with the minimal polynomial over its fraction field. Thus
$$
(m_{a,F})_i\in O\cap F\quad\text{for all }i.
$$
This use of integrality concerns every extension valuation containing the base ring; the membership of $a$ in the initially chosen $O$ alone would not give the coefficient conclusion.

**Rescaling before using the criterion.** Fix $O$ containing $k$ and choose $\beta$ from $\{1\}\cup\{z_i\}$ so that $\beta\ne0$ and $v_O(\beta)=h_z(O)$. Let $r=\beta^c\in F_0^\times$ and $a'=a/r$. The minimal-polynomial formula for scaling roots gives, with $d=\deg m_{a',F_0}=\deg m_{a,F_0}$,
$$
(m_{a,F_0})_i=r^{d-i}(m_{a',F_0})_i
$$
for $0\le i\le d$. Coefficients at larger indices vanish. To bound the coefficient of the scaled element, the proof considers any $V$ with $O\cap F_0\subseteq V$. For $x\in F_0$ with $v_O(x)\le h_z(O)$ the quotient $x/\beta$ belongs to $O\cap F_0$. Thus
$$
v_V(x)\le v_V(\beta).
$$
Taking $x=1$ and $x=z_i$ yields $h_z(V)\le v_V(\beta)$. Also $V$ contains $k$. The original height condition on $a$ now implies $v_V(a)\le v_V(\beta)^c$, so $a'\in V$.
The integral-coefficient criterion applies to $a'$ and gives $v_O((m_{a',F_0})_i)\le1$. Multiplying back by $r^{d-i}$ proves the claimed estimate
$$
v_O((m_{a,F_0})_i)\le h_z(O)^{c(d-i)}.
$$
The proof works with the multiplicative valuation groups; no archimedean absolute values, logarithms or numerical choices of extensions of $O$ enter the bound. See [reading `minpoly_coeff_mem_of_mem_all_extensions` and `scalar_descends`](../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L46-L82).

**Evaluating shifted coefficient polynomials.** The companion lemma `ev` in [P.M82018 78–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L78-L91) takes $q\in F_0[X]$ with $q_i=n_i(m_{a,F_0})_{i+1}$, for natural integers $n_i$. For $i+1\le d$, the valuation of the term $q_i a^i$ is bounded by
$$
h_z(O)^{c(d-i-1)}h_z(O)^{ci}
=h_z(O)^{c(d-1)}
$$
because $n_i$ belongs to every valuation subring. For $i+1>d$ the term is zero. The sum inequality and $d\le [K:F_0]$ give $H(k,z,c[K:F_0],q(a))$. Both $m_{a,F_0}/X$ with its constant term discarded (the polynomial `divX`) and the formal derivative of the minimal polynomial have the required shifted coefficients, with $n_i=1$ and $n_i=i+1$, respectively.

**A bounded nonzero scalar from the base field.** If $a\ne0$, the constant coefficient of its minimal polynomial is nonzero. In [P.M82018 93–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L93-L103) the source sets
$$
r=-(m_{a,F_0})_0,\qquad
\psi=(\operatorname{divX}m_{a,F_0})(a).
$$
Evaluating $m_{a,F_0}=X\operatorname{divX}m_{a,F_0}+(m_{a,F_0})_0$ at $a$ gives $r=\psi a$. The preceding two coefficient estimates show
$$
r\ne0,\qquad H(k,z,c[K:F_0],\psi),\qquad
H(k,z,c[K:F_0],r).
$$
This is the result `v111333` (reading `exists_bounded_multiple_in_adjoin`). In particular, the base-field multiple used in P.M05357 comes from the constant coefficient of a minimal polynomial, and is not an arbitrary denominator introduced without a height estimate.

### Where a bounded polynomial guarantees an étale generator

The same scalar calculation controls the exceptional polynomials in the height and basis-change arguments. For [P.M82018 108–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L108-L117) assume characteristic zero, $z$ nonempty and algebraically independent, and $[K:F_0]\le s$. If $a\ne0$ and $H(k,z,c,a)$, the scalar $r$ just obtained lies in $F_0$ and satisfies $H(k,z,cs,r)$. Applying the valuation-to-degree input to $r$ gives a polynomial $p\in k[X_i]$ with $r=p(z)$ and $\deg p\le cs$; it is nonzero because $r$ is nonzero.
For a valuation subring $O$ containing $k$ and all $z_i$, one has $h_z(O)=1$. Thus $v_O(a)\le1$ and $v_O(\psi)\le1$. If moreover $v_O(p(z))=1$, then
$$
1=v_O(\psi)v_O(a)
$$
forces $v_O(a)=1$. This is the unit criterion `w225675`, reading `norm2`. The condition $v_O(p(z))=1$ says that $p(z)$ has nonzero residue. Mere nonvanishing in $K$ would allow $p(z)$ to lie in the maximal ideal.

**The polynomial ensuring the derivative is a unit.** In [P.M82018 119–135](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L119-L135), let $\theta$ generate $K/F_0$ and suppose some $\phi\ne0$ has $H(k,z,s,\phi)$ and $H(k,z,s,\phi\theta)$. Apply the nonzero scalar lemma to $\phi$, obtaining $r=\psi\phi\in F_0^\times$ with $\psi$ of height exponent at most $s^2$. Then the element
$$
t=r\theta=\psi(\phi\theta)
$$
also generates $K/F_0$ and satisfies $H(k,z,s^2+s,t)$. For the minimal polynomial $\chi$ of $t$, characteristic zero gives $\chi'(t)\ne0$. The shifted-coefficient estimate bounds its height by $(s^2+s)s$. Apply the unit criterion to this derivative to obtain $p\ne0$ with
$$
\deg p\le (s^2+s)s^2.
$$
At a valuation containing all coordinates of $z$ with $v_O(p(z))=1$, the minimal-polynomial coefficient estimate for $t$ puts all coefficients of $\chi$ in $O$. The polynomial is monic, it vanishes at $t$, and its evaluated derivative has valuation one. These are exactly the four clauses of the source's `IsEtaleGenerator` predicate. The earlier `derivationPreservationEtaleAdjoin` theorem (the argument `eta` here) extends preservation of the valuation ring from $F_0$ to $F_0(t)=K$. This conclusion applies to the given $\mathbb Z$-derivation, not just to a newly chosen derivation.

**Making finitely many other elements units at the same place.** In [P.M82018 137–156](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L137-L156), assume also a finite set $S$ of at most $s$ nonzero elements of $K$, with a multiplier of exponent $s$ for each element as for $\theta$. For $a\in S$, apply the unit criterion both to its multiplier $\phi_a$ and to $\phi_a a$, obtaining polynomials $p_a,q_a$ of degree at most $s^2$ each. At a valuation containing $z$, every polynomial evaluation over $k$ lies in $O$; therefore if the evaluation of a product is a unit then the evaluation of each factor is a unit. This is the divisibility lemma P.M82018 34–38. Consequently $v_O(p_a(z)q_a(z))=1$ implies $v_O(\phi_a)=v_O(\phi_a a)=1$, hence $v_O(a)=1$.
Multiply all $p_aq_a$ and the polynomial controlling $\chi'(t)$. The polynomial ring is a domain, so the resulting polynomial is nonzero. Its total degree is at most
$$
(s^2+s)s^2+2s^3=s^4+3s^3\le(s+2)^4.
$$
The last inequality is the explicit natural-number identity in line 156, with difference $5s^3+24s^2+32s+16$. At every valuation whose ring contains the coordinates of $z$ and where this product evaluates to a unit, each component polynomial evaluates to a unit. This simultaneously gives derivation preservation and unit values for every member of $S$. Compare [reading `norm2`, `exists_poly_derivation_extends`, `reduction_main`](../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L114-L162).

### Changing the transcendence basis with a bounded presentation

A related use of the same trace-space argument is [P.M63374 144–209](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L144-L209). It retains the original generators rather than assuming that two transcendence bases have comparable heights without proof.

**The relation lemma for a full-size tuple.** In `rel`, let $n=|\iota|\le s$ and take a tuple $w$ indexed by $\operatorname{Option}(\iota)$, so its length is $n+1$. Suppose $\phi\ne0$ and the height conditions hold at exponent $c$ for $\phi$ and every $\phi w_i$. Retain the primitive generator $b$ with height exponent $c'$ and the finite-degree bound $s$. In contrast with P.M86469 23–50, no independent complement is required, because the original tuple already has $n+1$ entries. Put
$$
B_1=(s+1)c+c's+1,\qquad e_1=sB_1^s.
$$
If no nonzero relation of degree at most $(s+1)e_1$ vanishes at $w$, the exponent box gives $(e_1+1)^{n+1}$ independent monomials. Multiplication of every monomial by $\prod_i\phi^{e_1}$ preserves independence. Its height exponent is at most $(s+1)ce_1$, so the same trace-space estimate gives
$$
(e_1+1)^{n+1}\le s((s+1)ce_1+c's+1)^n
\le sB_1^n(e_1+1)^n.
$$
Cancellation would imply $e_1+1\le sB_1^n\le e_1$. This is the precise degree estimate used in the basis-change proof; the doubled contribution $2(s+1)c$ in P.M86469 belongs to the separate complement argument.

**A primitive element from a linear span.** The lemma [P.M63374 36–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L36-L54) first notes that a finite family generating $K$ over $k$ also generates it over a larger intermediate field $F$; if $K/F$ is algebraic, this is a finite extension. The second lemma finds a primitive element over $F$ in the $k$-linear span of such a family. To see why the span suffices, fix the canonical embedding $i_0:K\to\overline K$ over $F$. Each different $F$-embedding $\sigma$ has a proper equalizer subspace on that span: otherwise it would agree with $i_0$ on every member of the generating family, and then agree on $K$ by field-generation induction. Since $k$ is infinite and there are finitely many embeddings, their proper equalizer subspaces do not cover the span. An element outside all of them separates $i_0$ from every other embedding. The characteristic-zero primitive-element criterion implies that this element generates $K/F$. This argument gives a primitive element in a linear span, not the bounded integer weights of P.M19827 72–118.

In the application let $F_z=k(z)$ and $F_u=k(u)$ for the two given transcendence bases. Write $\theta_0$ for the original primitive element. The hypotheses give $[K:F_z]\le s$, a nonzero multiplier $\phi$ for $\theta_0$ and a nonzero multiplier $\psi$ for all $u_i$, with both multipliers and their indicated products of $z$-height exponent $s$. The finite field-generating family is $\{\theta_0\}\cup\{z_i\}$. Both extensions are algebraic because the two tuples are transcendence bases. The displayed family generates $K$ over each base field, so finite generation makes both extensions finite.

**A bound on every member of the original linear span.** The scalar lemma applied to $\phi$ replaces $\theta_0$ by a nonzero $F_z$-multiple which still generates over $F_z$ and has $z$-height exponent $s^2+s$. If $a$ lies in the $k$-linear span of the original generating family, then $H(k,z,s+1,\phi a)$ follows from the height submodule: the term $\phi\theta_0$ has exponent $s$, and each $\phi z_i$ has exponent at most $s+1$. The common nonzero multiplier for the tuple $(a,u)$ is $\phi\psi$. Its height and that of all its products with the tuple are at most $s+1+s$:
$$
(\phi\psi)a=(\phi a)\psi,\qquad
(\phi\psi)u_i=\phi(\psi u_i).
$$
Apply the full-size relation lemma with $c=s+1+s$ and $c'=s^2+s$. It gives a nonzero polynomial vanishing at $(a,u)$ with total degree at most
$$
M=(s+1)s\bigl((s+1)(s+1+s)+(s^2+s)s+1\bigr)^s.
$$
The independence of $u$ allows the leading-coefficient lemma to be used with respect to $u$, not $z$. Hence for every such $a$ there is $r_a\in F_u^\times$ with
$$
H(k,u,M,r_a),\qquad H(k,u,M,r_a a),\qquad
\deg m_{a,F_u}\le M.
$$
This establishes the key statement in P.M63374 191–200.

**Choose the new generator and control its exceptional polynomial.** Select a primitive element $t$ over $F_u$ from the original span, by the equalizer argument above. Its minimal-polynomial degree is the extension degree $[K:F_u]$, so $[K:F_u]\le M$. Replace $t$ by $\theta_1=r_t t$ for the multiplier from the key statement; then $\theta_1$ still generates over $F_u$ and has $u$-height exponent at most $M$.

The lemma [P.M63374 104–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L104-L113) applies the shifted-coefficient estimate to the derivative of the minimal polynomial of such a generator. Its derivative value has height exponent at most $M[K:F_u]$. The nonzero scalar lemma again produces a nonzero element of $F_u$ equal to this value times a bounded factor. The valuation-to-degree input represents this scalar as $p(u)$ for $p\ne0$ of total degree at most $M[K:F_u]^2\le M^3$. With all $u_i$ in a valuation subring containing $k$ and $v_O(p(u))=1$, the derivative is a unit and the minimal-polynomial coefficients are integral, exactly as in the preceding unit argument. Thus the new generator and its minimal polynomial satisfy the étale-generator condition at all such places. Unlike the unit criterion in P.M82018 108–117, this proof invokes the version of the valuation-to-degree lemma which also handles an empty basis.

**Recover bounded descriptions of the old basis.** Apply the key statement to each original $z_i$, and multiply its nonzero multipliers $r_{z_i}$ to get $\lambda=\prod_i r_{z_i}$. The product inequality gives the exponent $nM\le sM$ for $\lambda$. To bound $\lambda z_i$, split off $r_{z_i}$ from the product and use the height estimate for $r_{z_i}z_i$; the other $n-1$ factors have exponent $M$. Thus $H(k,u,sM,\lambda z_i)$ for every $i$ as well. This gives the original coordinates' new bounded presentation in the form required by the theorem. The growth lemma P.M63374 174–176 bounds the combined budget $M^3+sM$ by $\operatorname{ackIterate}(6,100,s)$. The degree and multiplier bounds are obtained separately before that combination. See [reading `rel` and `exists_bounded_basis_change`](../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L149-L214).

**The primitive element used in the descended field.** To relate the preceding linear-span construction to P.M05357, the auxiliary lemma [P.M86469 51–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L51-L74) works with $D/\Omega/k$, where $\Omega=k(e)$, $D=\Omega(c_i)$ and $t$ is a transcendence basis of $\Omega/k$. Select $u$ as a transcendence basis of $D/\Omega$ from the finite family $(c_i)$. The combined tuple $(t,u)$ is a transcendence basis of $D/k$ by the tower theorem.
The proof first verifies the field equality $D=k(e,c)$ by induction on the adjoining operations in $\Omega(c)$, using generation by $e$ to include every scalar from $\Omega$. As the extension of $k(t,u)$ to $D$ is algebraic and finitely generated, it is finite. Apply the primitive-element-in-span lemma with the family $(e,c)$ and base $k(t,u)$ to obtain $\theta$ in its $k$-span satisfying
$$
D=k(t,u)(\theta)=k(\theta,t,u).
$$
This verifies the generation equality, not merely algebraicity of $D$ over the displayed field. In P.M05357 67–95 the previously chosen common multiplier controls all members of this span, hence $\theta$ too; and the positive transcendence degree follows from the nonalgebraic trace generator. The resulting relation for $(\theta,t,u)$ is the application of the complement version of the relation lemma above, with the exact budget of P.M86469 75–78. See [reading `exists_relative_generators_and_primitive`](../Edition/P/UniformPoints/B/BoundedAlgebraicDependence.lean#L56-L83).

### Using that presentation to choose a bounded generic fibre power

The second assembly is [P.M41029 13–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41029.lean#L13-L33), original `w058720` (reading [effective_descent_of_trace_bound](../Edition/P/UniformPoints/E/EffectiveDescentInputAssembly.lean#L18-L38)). The conclusion in P.M16746 54–56 gives a tuple of points of the parameter fibre whose full relation ideal over $\overline{\mathbb Q}$, including the parameters, is contained in that of every other tuple of the same length in the fibre, and whose generated field contains a nontrivial general-type subfield.

The assembly begins with the dominance witness for the fibre and the bounded-generator result above it (P.M89462). First show that the given subfield lies in the field $K(\xi)$ generated by the generic fibre coordinates. Then obtain the bounded polynomial ratios with nonzero denominator. Let $c=C_1(s)$ be the bound for that result. The growth lemma [P.M19827 550–560](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L550-L560) chooses budgets $B,g,G$ satisfying

$$
\begin{aligned}
(s+2)(c+1)^s+s&\le B,\\
U(10,U(65,2s+2)+c+2)&\le g,\\
(g+2)^B+2B+g+1&\le G.
\end{aligned}
$$

The lemma also bounds $\operatorname{ack}(8,C+1)$ by $\operatorname{ackIterate}(8,100,s)$ whenever $C\le\operatorname{ackIterate}(7,100^2,U(3,G)+2)$. This implication holds for each such $C$ without assuming either bounding function is monotone.

In P.M41029 25–30 the preparatory field and relation lemmas construct the fields $\Omega,F,R,M$ and the presentation data needed by P.M05357. The leading-coefficient lemma supplies the primitive-element multiplier. The assembly invokes the trace-height result at $U(3,G)+2$, obtaining $D$, a basis of positive size, and its bounded equation. In lines 31–32 it uses the general-type algebraic-cover input via [P.M19827 533–549](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L533-L549), with the number of copies $\operatorname{ack}(8,C+1)$ for the presentation bound $C$.

The earlier fibre-power lemma [P.M19827 145–181](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L145-L181), original `fin`, constructs independent copies of the finitely generated field over $\Omega$. Their compositum is countable and embeds in the uncountable algebraically closed ambient field $K$. The independent copies of the positive-size relative transcendence basis of $D$ remain algebraically independent. Let $M$ be the compositum of the copies of $D$ inside the larger compositum of the copies of $R$. The cover input produces a general-type field $W$ over the original base, with $W\subseteq M$ and $M$ algebraic over $\Omega(W)$ (P.M19827 161–166). Its image cannot be the bottom field, since that would make a relative basis element algebraic over $\Omega$. The lemma transports all relations of the joint tuple to every tuple of the same length satisfying the individual fibre relations. Their relation ideals may differ. Finally P.M41029 33 uses the generic-fibre relation characterization in both directions to obtain actual fibre points and the universal relation inclusion, with the budget from the growth lemma. This is the input to the later polynomial obstruction on a generic fibre power.

### Why independent copies give the universal relation inclusion

The relation-transfer step in the preceding fibre-power construction is [P.M19827 119–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L119-L143), original `w001061` and `w401430`, reading `exists_linear_factor_of_ker_le` and `joint_relations_of_independent_copies`. Let $\rho$ be a finite tuple in a field $R$ over $\Omega$, let $j_i:R\to E$ be $\Omega$-embeddings indexed by a finite set $I$, and let $x=(x_{i,l})$ be an array over another extension $K/\Omega$. Write $I_\Omega(z)$ for the kernel of evaluation over $\Omega$. Assume

$$
I_\Omega(\rho)\subseteq I_\Omega(x_i)\qquad(i\in I).
$$

The extra hypothesis on the embeddings is that for any linearly independent family $(b_a)$ in $R$ over $\Omega$, the family of products $\prod_{i\in I}j_i(b_{J(i)})$, indexed by all functions $J$ from $I$ into the index set of the family, is linearly independent over $\Omega$. The generic-compositum input supplies this extra independence across different copies.

**Factoring the row evaluations (lines 119–127).** For linear maps $f:V\to N$ and $g:V\to P$ with $\ker f\subseteq\ker g$, the source factors $g$ through $V/\ker f$, identifies this quotient with the range of $f$, and extends the resulting linear map on that range to $N$. The resulting $u:N\to P$ satisfies $u(f(v))=g(v)$. Apply this construction to the two polynomial evaluations at $\rho$ and $x_i$. For each $i$ we obtain an $\Omega$-linear map $u_i:R\to K$ satisfying

$$
u_i(Q(\rho))=Q(x_i)
$$

for every polynomial $Q$ over $\Omega$. The target row may satisfy additional relations. The next step uses only the linearity of $u_i$.

**Combining the row maps (lines 128–143).** Choose an $\Omega$-vector-space basis $b$ of $R$. The products $\prod_i j_i(b_{J(i)})$ are linearly independent by the hypothesis on the embeddings. Consequently the linear-combination map on finitely supported coefficient families of these products has zero kernel. Apply the same factorization lemma to it and to the linear-combination map on the corresponding products $\prod_i u_i(b_{J(i)})$. This gives an $\Omega$-linear map $\Lambda:E\to K$ with the prescribed values on all the basis products.

By multilinear extensionality on the basis $b$, these values imply

$$
\Lambda\left(\prod_{i\in I}j_i(r_i)\right)
=\prod_{i\in I}u_i(r_i)
\qquad(r_i\in R).
$$

For a monomial in the joint array variables, group its factors by row and apply this equality to $r_i=\prod_l\rho_l^{m_{i,l}}$. The defining property of $u_i$ evaluates this row monomial at $x_i$. Including the scalar coefficient and then using additivity proves, by polynomial induction,

$$
\Lambda\bigl(P((j_i(\rho_l))_{i,l})\bigr)=P(x)
\qquad(P\in\Omega[X_{i,l}]).
$$

Thus any polynomial vanishing on the independent-copy array vanishes on $x$. The inclusion can be strict when the rows of $x$ satisfy additional relations.

**Using the inclusion over the original coefficient field (P.M19827 145–181).** In `fin`, $R$ is finitely generated over the countable field $\Omega$ by $\rho$, and $\Omega$ is relatively algebraically closed in $R$. For the given $n>0$, the generic-compositum input supplies $n$ copies $j_i$ of $R$ over $\Omega$, with a finitely generated compositum $L$ and the product-independence property above. Since $L$ is countable, the embedding hypothesis gives $\phi:L\to K$. Set $\xi_{i,l}=\phi(j_i(\rho_l))$. Injectivity identifies each row's kernel with $I_\Omega(\rho)$ and preserves the joint kernel.

For the original coefficient field $k$, let $e$ generate $\Omega$ over $k$. A polynomial over $k$ in the parameter and row variables can be evaluated first at $e$ in the parameter variables, leaving a polynomial over $\Omega$ in the row variables. The evaluation identity `ev` identifies this two-stage evaluation with the original joint evaluation. The preceding inclusion therefore yields the desired inclusion of the kernels over $k$ for the combined arrays $(e,\xi)$ and $(e,x)$, with the images of $e$ in $K$ understood. It applies to every $x$ satisfying the individual $\Omega$-relations.

For the other conclusion of `fin`, take the given transcendence basis $u$ of size $d>0$ for $D/\Omega$ and extend it by a transcendence basis of $R/D$. The generic-compositum input preserves algebraic independence of the combined copies of these bases. In particular the copies of $u$ are independent. The free-compositum lemma applied to the restrictions of $\phi\circ j_i$ to $D$ gives a field $M$ with embeddings $j'_i:D\to M$ and $v:M\to K$ whose compositions recover those restrictions. The copies generate $M$ over $\Omega$ and $\operatorname{trdeg}_\Omega M=n\operatorname{trdeg}_\Omega D$. This is the independent-compositum condition of P.M91941 11–12. The general-type input therefore gives a field $W/k$ of general type with $M$ algebraic over $\Omega(W)$. To see why $v(W)$ lies in the field generated by the combined tuple, first use generation by $e$ to include the image of $\Omega$, and then generation by $\rho$ in every copy of $R$ to include the image of every copy of $D$. These copies generate $M$. The general-type transport input applies to the field generated over $k$ by the image of $W$.

If this last field were the bottom intermediate field over $k$, every image of an element of $W$ would be a scalar from $k$ and hence algebraic over $\Omega$. Thus every element of $v(\Omega(W))$ would be algebraic over $\Omega$. Since $M$ is algebraic over $\Omega(W)$, transitivity would make $v(j'_0(u_0))$ algebraic over $\Omega$. But $v(j'_0(u_0))=\phi(j_0(u_0))$ belongs to the algebraically independent family above, using $D\subseteq R$. The indices exist because $n>0$ and $d>0$. This proves the nontriviality required in the fibre-power conclusion.

See the [reading factorization and relation proof](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L124-L148) and [reading fibre-power lemma](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L150-L186). The linear maps used in the relation argument are not the embeddings used in the general-type argument; the proof needs both constructions for different conclusions.

### Preparing the bounded field model for the trace argument

The preparatory theorem [P.M19827 363–514](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L363-L514), original and reading `pre`, supplies the data used by P.M41029 before applying the trace-height result. Retain the notation of the preceding two sections and put $k_0=\overline{\mathbb Q}$. The parameter tuple comes from a finite generating tuple $e$ of $\Omega/k_0$, and $F$ is an algebraic closure of $\Omega$ inside the algebraically closed ambient field $K$. These fields are chosen in [P.M19827 520–529](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L520-L529), original `v929462`; $\Omega$ is countable because it is finitely generated over the countable field $k_0$. The input to `pre` includes the size-$s$ bounded-defect condition on the parameter tuple, $|\iota|+N\le s$, the size-$s$ equations $T$, the exact generic-point test over $K$ for the fibre tuple $\xi$ in an extension $L/K$, and the bounded ratio presentation of size $c$ with a nonzero denominator and a nontrivial general-type ratio field. The budgets $B,g,G$ satisfy the three inequalities displayed in the preceding section.

#### The field model, its evaluation kernels and scalar descent

The following details expand the field-theoretic part of `pre` without repeating
the trace-height and coefficient-presentation estimates. Write $k_0=\overline{\mathbb Q}$.
The field symbols in each auxiliary lemma are local to that lemma.

**Evaluation in a field tower.** The first identities in
[P.M19827 19–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L19-L27)
(`w468006`, `w441663`, `ev`; [reading lines 24–32](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L24-L32))
are used both for constructing the model and for comparing the prime ideals.
For a $k$-embedding $j:L\to E$ and a polynomial $Q$ over $k$,

$$
Q(j\circ x)=j(Q(x)).
$$

This follows from compatibility of polynomial evaluation with composition of
algebra homomorphisms. Since the field homomorphism is injective,
$I_k(j\circ x)=I_k(x)$, as an equality of ideals, not just equality on bounded tests.

For $k\subseteq\Omega\subseteq E$, the parameter tuple $e$ is in $\Omega$ and
the point tuple $x$ is in $E$. The map defining $Q_e$ sends $X_i$ in the
parameter block to the constant $e_i$, and $Y_l$ in the point block to $Y_l$.
Its composition with evaluation at $x$ is a $k$-algebra homomorphism.
The evaluation homomorphism at the combined tuple agrees with that composition
on every variable in either summand of the disjoint index set. The source uses
extensionality on those generators to conclude $Q_e(x)=Q(e,x)$ for every $Q$.

**From closed-field points to arbitrary extension-valued solutions.**
[P.M19827 28–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L28-L33)
(`w844245`; [reading `aeval_zero_of_vanishing_over_closed`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L33-L38))
takes an algebraically closed extension $K/\Omega$, a finite variable set,
and a set $T$ of polynomials over $\Omega$.
If $P$ vanishes at all $K$-valued common zeros of $T$, the vanishing-ideal
identity gives $P\in\sqrt{(T)}$. The zero loci of $T$ and of its generated
ideal agree because evaluating a polynomial is a ring homomorphism.
For any field extension $E/\Omega$ and common zero $y$ in $E$,

$$
(T)\subseteq I_\Omega(y),\qquad
\sqrt{(T)}\subseteq I_\Omega(y).
$$

The second inclusion uses primeness of the evaluation kernel. Consequently
$P(y)=0$. Neither algebraic closedness of $E$ nor finite generation of $T$
is required. In `pre` this is the implication used to transfer the
$K$-point genericity test to arbitrary extension-valued tuples.

**Nonzero denominators.**
[P.M19827 34–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L34-L39)
(`w348245`; [reading `rescaleUnit`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L39-L44))
starts with the fraction representation $a=p(x)/q(x)$ given by membership in
the generated intermediate field. If $q(x)=0$, division in the field as
formalized in Lean gives $a=0$; the proof replaces the numerator and denominator
by $0$ and $1$. Otherwise multiplication by the nonzero $q(x)$ gives
$p(x)=q(x)a$. This is why the resulting representation always has a nonzero
denominator, even before it is used in a finite product of denominators.

**Constructing the two fields rather than postulating them.**
[P.M19827 185–194](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L185-L194)
(`w763651`; [reading `exists_generated_field_tower_lift`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L190-L199))
chooses the intermediate fields $R=\Omega(\xi)$ and $M=F(\xi)$ inside $L$.
The restriction of scalars of $M$ to $\Omega$ contains every $\xi_l$ and thus
contains $R$. The map $j:R\to M$ is the inclusion with codomain restricted to
$M$, and $v:M\to L$ is its underlying field inclusion. The model coordinate
$\rho_l$ is $\xi_l$ equipped with its membership proof in $R$.
The $k$-algebra structures are compositions through $\Omega$; the two
scalar-tower identities are verified on scalars. To show generation of the
whole field, the proof uses `w887455` in
[P.M57778 21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57778.lean#L21-L22)
([reading `adjoin_eq_top_of_le`](../Edition/P/AdditionalResults/G/GeneralTypeDescentAndProducts.lean#L27-L28)).
This lemma lifts the inclusion of an intermediate field in the field generated
by the underlying values of its proposed generators to an inclusion inside
that intermediate field. Here the underlying values of both tuples are
exactly the original $\xi_l$. It proves the required identities

$$
\Omega(\rho)=R,\qquad F(j\circ\rho)=M,\qquad v(j(\rho_l))=\xi_l.
$$

The first two statements are generation identities in two different ambient
fields; the last is an equality in $L$.

**The monomial bridge used in the general-type descent.**
[P.M84306 45–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L45-L63)
(`w287700`, `w938328`, `w535553`, `w209985`, `w560915`;
[reading lines 51–69](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L51-L69))
defines polynomial independence of a finite coefficient family $(c_n)$
relative to a tuple $x$ by the implication

$$
\sum_n Q_n(x)c_n=0\quad\Longrightarrow\quad Q_n=0\text{ for every }n.
$$

On the vector space of polynomial families $(Q_n)$ use the linear map
$\Phi(Q)=\sum_n Q_n(x)c_n$. Its basis is the product-indexed family with one
monomial in one component and zero in the other components. On the basis
indexed by $(n,m)$ its image is $x^m c_n$. The implication in the definition
is equivalent to injectivity of $\Phi$, hence to linear independence of the
image of this basis. This establishes the equivalence `w938328`.

If $x$ is algebraically independent and $(c_n)$ is linearly independent over
$k(x)$, each coefficient $Q_n(x)$ of a zero sum is zero by field-linear
independence. Algebraic independence gives $Q_n=0$, proving `w535553`.
Conversely `w209985` first proves independence over the generated subalgebra
$k[x]$: write each coefficient as a polynomial evaluation and use polynomial
independence. The fraction-field independence lemma then extends independence
to $k(x)$. No extra algebraic independence hypothesis is imposed in this
reverse implication. Finally with the singleton coefficient family $c=1$,
polynomial independence is precisely algebraic independence of $x$ (`w560915`).
In P.M19827 225–228 the proof uses `w560915` and `w938328` to pass from
algebraic independence to linear independence of the monomials over $F$.
It transfers the latter to $K$ via `v341924` and applies the two equivalences
in reverse.

#### Why the generic-point test permits descent of the coefficient field

These are the two field properties needed by the preparation theorem `pre`.
The original is project-04 [P.M19827 196–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L196-L230) (`toF`, `w177561`, `v341924`, `w877883`) and [232–251](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L232-L251) (`w281695`). Compare the [reading proof](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L201-L256).

Write $I_\Omega(x)$ for the evaluation kernel over $\Omega$. The finite coordinate tuple $\xi$ lies in an extension $L$ of $K$, with $\Omega\subseteq F\subseteq K\subseteq L$ and $F$ algebraically closed. The hypothesis `hK` (line 200) says that every polynomial over $K$ vanishing at $\xi$ vanishes at each $x\in K^\nu$ satisfying $I_\Omega(\xi)\subseteq I_\Omega(x)$. This is an implication about relations, not an assertion that every such $x$ has the full kernel of $\xi$.

**Return from the closed field to the generic tuple (`toF`, lines 196–198).** Map the ideal $I_\Omega(\xi)$ into $F[X_i:i\in\nu]$ by mapping its coefficients. The tuple $\xi$ satisfies every polynomial in the resulting image set. If a polynomial $P$ over $F$ vanishes at every $F$-valued solution of this set, the earlier vanishing lemma `w844245` implies $P(\xi)=0$. This uses algebraic closedness of $F$, not of $L$. In particular the test applies to a polynomial with arbitrary coefficients in $F$, even though the solution set is defined by relations over $\Omega$.

**Apply a linear functional to coefficients (`w177561`, lines 202–209).** Suppose $m_a$ are polynomials over $F$, $c_a\in K$, and for a finite index set $S$,

$$
\sum_{a\in S}c_a m_a(\xi)=0.
$$

For each admissible $x\in F^\nu$, its image in $K^\nu$ still satisfies the kernel inclusion, since the embedding preserves evaluations. The hypothesis `hK` therefore gives $\sum_a c_a m_a(x)=0$ in $K$. Now let $\phi:K\to F$ be any $F$-linear map. Applying it to this identity gives

$$
\sum_{a\in S}\phi(c_a)m_a(x)=0.
$$

Apply `toF` to the polynomial with coefficients $\phi(c_a)$ to obtain the same identity at $\xi$. The linear map is applied to a relation evaluated at an $F$-valued solution, not directly to elements of $L$; no multiplicativity of $\phi$ is assumed.

**Clear denominators before extending linear independence (`v341924`, lines 210–220).** Let $(\psi_a)$ be an $F$-linearly independent family in $F(\xi)$. Choose polynomials $p_a,q_a$ over $F$ with $q_a(\xi)\ne0$ and $p_a(\xi)=q_a(\xi)\psi_a$. For a finite relation $\sum_{a\in S}c_a\psi_a=0$ over $K$, put

$$
D=\prod_{b\in S}q_b(\xi),\qquad
m_a=p_a\prod_{b\in S\setminus\{a\}}q_b.
$$

Then $D\ne0$ and $m_a(\xi)=D\psi_a$ for $a\in S$. Apply `w177561` to the relation $\sum_a c_a m_a(\xi)=0$. Cancellation of $D$ yields $\sum_a\phi(c_a)\psi_a=0$. Independence over $F$ implies $\phi(c_a)=0$ for all $a\in S$. Since this holds for every $F$-linear functional on $K$, the dual-separation lemma implies $c_a=0$. This proves independence over $K$ without assuming $K/F$ is finite.

**Match the transcendence degrees (`w877883`, lines 221–230).** Assume $F$ has characteristic zero. Let $J:E\hookrightarrow L$ be the given $F$-embedding of the finitely generated extension $E/F$, with image in $F(\xi)$. Corestrict $J$ to $E'=K(J(E))$ and call this map $j$. By construction $K(j(E))=E'$. Choose a transcendence basis $z$ of $E/F$. The monomials in $J(z)$ are linearly independent over $F$ and belong to $F(\xi)$; the preceding lemma makes them linearly independent over $K$. Hence $j(z)$ is algebraically independent over $K$. The earlier algebraicity lemma `w897264.v784864`, applied to $j$, $z$ and the generation property, gives algebraicity of $E'$ over $K(j(z))$. Thus $j(z)$ is a transcendence basis and

$$
\operatorname{trdeg}_K E'=\operatorname{trdeg}_F E.
$$

The proof invokes the supplied `GeneralTypeDescends` input with this equality and the generation property. This transfers general type of $E'/K$ to $E/F$; it does not establish general-type descent independently of that input.

**Relative algebraic closedness over the smaller field (`w281695`, lines 232–251).** Here characteristic zero is required for $\Omega$, and $F/\Omega$ is algebraic as well as algebraically closed. An element $a\in\Omega(\xi)$ algebraic over $\Omega$ is represented by $c\in F$: its minimal polynomial over $F$ is irreducible and of degree one. Choose $p,q$ over $\Omega$ with $p(\xi)=q(\xi)c$ and $q(\xi)\ne0$. Map the polynomial $p-cq$ to $K$ and apply `hK`. Injectivity of $F\hookrightarrow K$ gives

$$
p(x)=q(x)c\quad\text{for every }x\in F^\nu\text{ with }I_\Omega(\xi)\subseteq I_\Omega(x).
$$

There is at least one such $x$ with $q(x)\ne0$: otherwise `toF` applied to the coefficient-mapped polynomial $q$ would imply $q(\xi)=0$. For each $\Omega$-automorphism $\sigma$ of $F$, the tuple $\sigma(x)$ satisfies the same kernel inclusion. Since $p,q$ have coefficients over $\Omega$, their evaluations commute with $\sigma$, giving both

$$
p(\sigma(x))=q(\sigma(x))c,\qquad
p(\sigma(x))=q(\sigma(x))\sigma(c).
$$

The denominator remains nonzero, so $\sigma(c)=c$. The algebraic closure $F/\Omega$ in characteristic zero is Galois; the fixed-field lemma `InfiniteGalois.mem_bot_iff_fixed` implies $c$ comes from $\Omega$. This proves that $\Omega$ is relatively algebraically closed in $\Omega(\xi)$.

#### How the bounded equations control the model

The following details explain the bounded-coordinate step of `pre`. Use $k_0=\overline{\mathbb Q}$ and retain the model
fields and embeddings of `pre`. The size predicates here are the predicates of
the released proof, rather than logarithmic heights or bounds on extension degrees.

**Transporting a size certificate (P.M19827 259–261, `w064912`).**
[Original](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L259-L261);
[reading `size_at_most_map_iff`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L264-L266).
For a field homomorphism $j:R\to L$, the predicate
$S_g(z,a)$ (`BoundedAlgebraicPresentation z g a`) holds if and only if
$S_g(j\circ z,j(a))$ holds. Its integer-polynomial witness is the same in
both directions. The cardinality condition, nonzero polynomial condition and
size condition are unchanged. With the `none` coordinate denoting $a$, the
identity of evaluations is

$$
H(j(a),j(z))=j(H(a,z)).
$$

The coefficient map is the integer algebra map induced by $j$; injectivity of
$j$ gives the reverse implication for vanishing. No algebraic independence of
$z$ is required for this lemma.

**Why the joint ideal is a minimal prime (P.M19827 262–284, `w750059`).**
[Original](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L262-L284);
[reading `bounded_generators_of_defect_ideal_equations`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L267-L289).
Take $e:\iota\to\Omega$ generating $\Omega/k_0$ and $\rho:\nu\to R$.
Let $g\ge1$, $|\iota|+|\nu|\le g$; the parameter kernel $I_{k_0}(e)$
satisfies `KernelConsequences g`. The family $T$ consists of polynomials in the
joint variables satisfying `productCoeff g`. The hypothesis `gen` is the
following equivalence for every field extension $E/\Omega$ and tuple $x$:

$$
I_\Omega(\rho)\subseteq I_\Omega(x)
\quad\Longleftrightarrow\quad
A_e(x)=0\text{ for every }A\in T.
$$

Here $A_e$ is obtained by evaluating just the parameter variables of $A$ at
$e$, leaving the other variables indeterminate. In the polynomial ring
$k_0[X_i,Y_l]$ define

$$
J=\big(T\cup\{P(X):P\in I_{k_0}(e),\ \operatorname{productCoeff}(g,P)\}\big),
\qquad I=I_{k_0}(e,\rho).
$$

The source uses the injection `Sum.inl` for the parameter-only polynomials.
The reindexing rule preserves their size bound because the injection is
one-to-one and $g\ge1$. Both types of generators lie in $I$: for $T$ use
`gen` at $\rho$ and for the parameter-only polynomials use evaluation after
renaming. Thus $J\subseteq I$, and $I$ is prime as an evaluation kernel in a
field. To apply the supplied `tupleAndIdealClosureBounds` input, it remains to
show minimality of $I$ over $J$.

Let $\mathfrak p$ be any prime satisfying $J\subseteq\mathfrak p\subseteq I$.
In lines 271–274 the source realizes $\mathfrak p$ as the kernel of a tuple
$x$ in the field

$$
E=\operatorname{Frac}(k_0[X,Y]/\mathfrak p).
$$

Its coordinates are the images of the residue classes of the variables.
For every joint polynomial $Q$,

$$
Q(x)=0\quad\Longleftrightarrow\quad Q\in\mathfrak p.
$$

Indeed evaluation is the quotient map followed by the injective map into the
fraction field. Write $x_X,x_Y$ for the two restrictions of the tuple.
Pulling $\mathfrak p$ back along the parameter-variable inclusion gives a
parameter ideal contained in $I_{k_0}(e)$, since $\mathfrak p\subseteq I$.
It contains all size-$g$ members of $I_{k_0}(e)$ because $J\subseteq\mathfrak p$.
The `KernelConsequences` hypothesis gives the reverse ideal inclusion, so
$I_{k_0}(x_X)=I_{k_0}(e)$. This is where bounded generation of the parameter
relations is needed; having just a finite list of arbitrary relations would
not suffice.

The field-lifting lemma `w329800.S.w620623` now supplies a $k_0$-embedding
$\phi:\Omega\to E$ sending $e_i$ to $(x_X)_i$. The source makes $E$ an
$\Omega$-algebra using this map and supplies the scalar tower over $k_0$.
Thus the combined tuple is $(\phi(e),x_Y)$. For $A\in T$ the containment
$J\subseteq\mathfrak p$ gives $A(x)=0$. The identity `ev` turns this into
$A_e(x_Y)=0$, so `gen` gives $I_\Omega(\rho)\subseteq I_\Omega(x_Y)$.
For every $Q\in I$, its specialization $Q_e$ belongs to $I_\Omega(\rho)$
by `ev`. Hence $Q_e(x_Y)=0$, and applying `ev` again gives $Q(x)=0$.
Consequently $Q\in\mathfrak p$. This proves $I\subseteq\mathfrak p$, and
therefore $I=\mathfrak p$.

The minimal-prime part of the closure input now gives bounded generators for
$I$ at size $U(25,g)$. Along with the coordinate count bound this is precisely
`BoundedDefectTuple (U 25 g) (e,ρ)`. Neither the equality $J=I$ nor a bound on
all elements of $I$ is asserted. The application in `pre` uses $g=2s+2$ here,
and only subsequently invokes the coordinate-size estimate at $U(65,2s+2)$.

**Why bounded generators suffice for recovering the parameter kernel.**
The lemma `w020736.le` in
[P.M99259 14–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L14-L18)
([reading `KernelConsequences.of_dist_le2` and `.le`](../Edition/P/AdditionalResults/B/BoundedPolynomialMonotonicity.lean#L20-L24))
is an ideal-generation argument. If $I$ is generated by a set of size-$g$
polynomials, it equals the ideal generated by all size-$g$ members of $I$:
one inclusion follows from containment of the specified generators in this
larger set, and the other follows because all of its members belong to $I$.
Thus to prove $I\subseteq J$ it suffices to prove membership in $J$ of every
size-$g$ member of $I$. This is exactly the direction used for the pullback
of the prime $\mathfrak p$ in the preceding argument; no degree bound on
arbitrary ideal combinations is involved.

**Lifting a parameter field from equality of evaluation kernels.**
[P.M99418 47–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99418.lean#L47-L60)
(`w620623`; [reading `exists_int_lift_of_reduction`](../Edition/P/UniformPoints/G/GenericLinearFormSpecialization.lean#L53-L66))
takes a tuple $w$ generating a field $W/k$ and a tuple $r$ in another field $L/k$,
with $I_k(w)=I_k(r)$. The source first shows that $W$ is the fraction field of
$A=\operatorname{im}(\operatorname{ev}_w)$, using field generation to write
each element of $W$ as a fraction of polynomial evaluations.
The range-restricted evaluation map onto $A$ is surjective. The implication
$P(w)=0\Rightarrow P(r)=0$ allows evaluation at $r$ to factor through this
surjection, giving a $k$-algebra map $f:A\to L$ with $f(P(w))=P(r)$.
To prove injectivity, write an element in the kernel of $f$ as $P(w)$ by
surjectivity; $P(r)=0$ implies $P(w)=0$ by the other kernel inclusion.
The fraction-field lift of the injective map $f$ is now defined on all of $W$.
Evaluating this lift on the images of the variable polynomials proves that it
sends $w_i$ to $r_i$ for each $i$. This is the embedding used to equip the
fraction field of the prime quotient with its $\Omega$-algebra structure.
The argument needs equality of full kernels. In general, agreement on bounded
tests alone would leave higher degrees open. Here bounded generation and the
known inclusion of kernels supply the other inclusion.

#### Assembly of the bounded field model

**Generic relations and the smaller fields (lines 384–420).** Evaluate the parameter variables of each equation $A\in T$ at $e$, leaving the point variables indeterminate, to obtain a polynomial $A_e$ over $\Omega$. The evaluation identity `ev` (P.M19827 24–27) identifies evaluation of $A_e$ with evaluation on the combined tuple. For every field extension $E/\Omega$ and every $x\in E^N$ the proof establishes

$$
I_\Omega(\xi)\subseteq I_\Omega(x)
\quad\Longleftrightarrow\quad
A_e(x)=0\ \text{for all }A\in T.
$$

For the forward implication every $A_e$ belongs to $I_\Omega(\xi)$ by the generic-point test over $K$. Conversely every polynomial over $\Omega$ vanishing at $\xi$ vanishes on the $K$-fibre; the Nullstellensatz over $K$ gives the radical-ideal implication at every $E$-valued solution (P.M19827 28–33). In particular a relation over $K$ holding at $\xi$ holds at every $K$-tuple satisfying the $\Omega$-kernel inclusion.

Every coefficient of an original ratio polynomial $a_o$ has a polynomial over $k_0$ that vanishes at that coefficient and the parameters, but not at some alternative value with the parameters unchanged. The separating-polynomial lemma (P.M19827 40–46) specializes the parameter variables and obtains a nonzero univariate polynomial over their generated field. Each coefficient is therefore algebraic over the image of $\Omega$, hence algebraic over the image of $F$. As $F$ is algebraically closed, it lies in the image of $F$ in $K$. This yields polynomials $b_o$ over $F$ with $a_o=\operatorname{map}(F\to K)(b_o)$, without increasing degree because the coefficient map is injective. The field-model lemma (P.M19827 185–194) takes $R=\Omega(\xi)$ and $M=F(\xi)$ as fields in $L$, with model coordinates $\rho$, the $\Omega$-embedding $j:R\to M$, and the $F$-embedding $v:M\to L$ satisfying $v(j(\rho_i))=\xi_i$. Here $R$ is generated over $\Omega$ by $\rho$, and $M$ is generated over $F$ by $j(\rho)$. Evaluation kernels over $\Omega$ are unchanged by these embeddings. Thus the generic relation characterization just proved holds also for the model $\rho$.

**Bounding the coordinates and choosing primitive elements (lines 421–467).** Choose a transcendence basis $t$ of $\Omega/k_0$ from $e$ and a transcendence basis $y$ of $R/\Omega$ from $\rho$ (P.M19827 47–57). Their combined tuple $z=(t,y)$, with $t$ mapped into $R$, is a transcendence basis of $R/k_0$ with at most $s$ coordinates. For brevity write $S_h(z,a)$ for the source's `BoundedAlgebraicPresentation z h a` predicate (an integer-polynomial size condition, not a logarithmic height). To apply the coordinate-size input, the source first bounds the joint evaluation kernel of $(e,\rho)$ using [P.M19827 262–284](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L262-L284). The ideal generated by the fibre equations and the bounded parameter relations lies in that kernel. Any prime between them has exactly the same parameter kernel: realize the prime by a tuple in the fraction field of its quotient ring, use bounded generation to recover the full parameter relations, and identify its parameter field with $\Omega$. The remaining coordinates then satisfy the specialized fibre equations, so the generic relation characterization forces every relation of $(e,\rho)$ into the prime. This proves minimality and permits the minimal-prime generator bound. With input $2s+2$, the kernel budget is $U(25,2s+2)$ and the coordinate-size input gives $S_{U(65,2s+2)}(z,a)$ for each coordinate $a$ of $(e,\rho)$.

The coefficient bounds for the $b_o$ follow by applying the separating-polynomial size lemma P.M19827 292–319, transporting the polynomial relations and both evaluation witnesses along the embeddings. The lemma argues by contradiction. If the joint tuple of the proposed coefficient and basis coordinates has no bounded nonzero relation, its bounded relation tests agree with an algebraically independent tuple. Extend this agreement to the parameter tuple and the alternative coefficient value. The transported separating polynomial makes the new distinguished coordinate algebraic over the new parameters, while the bounded relations for those parameters make them algebraic over the new basis coordinates. This contradicts algebraic independence. The resulting size for all coefficients over $j(z)$ is at most $g$, by the stated choice of $g$.

Each polynomial $b_o$ has at most $(c+1)^s$ monomials in its support, by P.M19827 65–71. There are $N+2\le s+2$ such polynomials. Hence the combined number of support coefficients plus the number of coordinates of $(e,\rho)$ is at most $B$. The primitive-sum lemma (P.M19827 328–338) applies separately to the support coefficients and to $(e,\rho)$. It gives a linear combination $\omega\in F$ of the support coefficients and a linear combination $\theta\in R$ of the coordinates, both with nonnegative integer weights. The images of the former coefficients lie in $k_0(j(z),\omega)$ inside $M$. Every coordinate of $(e,\rho)$ lies in $k_0(z,\theta)$ inside $R$. In particular

$$
R=k_0(z,\theta).
$$

The two combinations satisfy the size-$U(2,G)$ predicates over their respective basis tuples. The conversion to a nonzero polynomial relation at size increased by two (P.M19827 287–291) supplies the relation for $\theta$, with total degree at most $U(3,G)+2$. Write the relation as $P(z,\theta)=0$. Since $z$ is algebraically independent, substituting it leaves a nonzero polynomial in the last variable. The minimal polynomial of $\theta$ over $k_0(z)$ divides this polynomial. As $R=k_0(z,\theta)$, its degree is $[R:k_0(z)]$, hence at most $U(3,G)+2$.

**The ratio field after descent (lines 466–514).** The evaluation bound P.M19827 339–349 gives size $U(2,G)$ for $b_o(j(\rho))$. Each evaluation belongs to $\Omega(j(R),\omega)$, by the coefficient containment and generation of $R$. Form the ratios $w_i=b_{\mathrm{some}(i)}(j(\rho))/b_{\mathrm{none}}(j(\rho))$. The denominator is nonzero because its image under $v$ is the original nonzero denominator. The division lemma (350–352) gives size $U(3,G)$, so the ratios have nonzero polynomial relations of degree at most $U(3,G)+2$ over the basis $j(z)$. The output extends the ratio tuple by repeating $w_0$ at the parameter indices and extends $e$ by zeros at the ratio indices. Repeating an entry preserves the generated field, and adjoining zeros preserves $\Omega$. This aligns the two index sets in the trace-height input.

Two field properties complete the argument. The relative algebraic closedness of $\Omega$ in $R$ is proved using [P.M19827 232–251](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L232-L251). An element algebraic over $\Omega$ in $\Omega(\xi)$ lies in the image of $F$, and is represented as $p(\xi)/q(\xi)$ with $\Omega$-coefficients and nonzero denominator. The generic-point test transfers the cleared relation to the $F$-valued solutions. There is such a solution where $q$ is nonzero, by the Nullstellensatz. Applying every $\Omega$-automorphism of $F$ to that solution shows the element of $F$ is fixed by all these automorphisms, hence is in $\Omega$ by the characteristic-zero Galois fixed-field theorem. Injectivity of the model embeddings gives the required assertion in $R$.

The general-type condition descends from $K(v(w))$ to $F(w)$ by P.M19827 196–230. The generic-point test and the Nullstellensatz allow applying any $F$-linear functional $K\to F$ to the coefficients of a polynomial-evaluation relation. After clearing denominators, an $F$-linearly independent family in $F(\xi)$ therefore stays linearly independent over $K$. All the resulting coefficients vanish under every such functional, so are zero. Applying this to monomials in a transcendence basis gives algebraic independence over $K$, and consequently the equality of transcendence degrees required by the earlier general-type descent theorem. The ratio field over $F$ is nontrivial because otherwise each $v(w_i)$ would belong to the image of $F$ in $K$, contradicting the original nontriviality over $K$. This supplies the precise field and polynomial data for the call to P.M05357. See the [reading proof](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L368-L519) and its [auxiliary model and size lemmas](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L190-L357).

#### The coordinate-size and ideal-generation inputs

The arithmetic framework distinguishes a bounded algebraic presentation of a coordinate from an equation of bounded degree with unrestricted algebraic coefficients.
The three implications in w511577 of [P.M89610 56–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L56-L57) are proved together by w842544 in P.M53525.
Put $F=\overline{\mathbb Q}$, write $I_F(z)$ for the kernel of polynomial evaluation at a tuple $z$, and retain the hierarchy $U$ of the arithmetic framework.
A size-$g$ polynomial over $F$ has degree at most $g$ and all coefficients exceptional at parameter $g$.
A size-$g$ tuple has at most $g$ coordinates and its full evaluation kernel is generated by its size-$g$ polynomials.
A degree-generated ideal, by contrast, is generated by polynomials of bounded total degree without an arithmetic coefficient bound.
For $y$ algebraically independent over $F$, a bounded presentation of $a$ over $y$ means a nonzero integer relation on $(a,y)$ with the integer polynomial size bound and the bound on the length of $y$.
The degree-only presentation permits coefficients in $F$ and imposes the degree bound alone.
The theorem applies in any field extension of $F$ with the joint cardinality bound $|\sigma|+|\kappa|\le g$, where $\sigma$ indexes $a$ and $\kappa$ indexes $y$.
Its three outputs have different sizes:
$$
\begin{gathered}
\text{bounded presentations of all }a_l
\ \Longrightarrow\ \text{size-}U(60,g)\text{ tuple }a,\\
\text{degree-only presentations of all }a_l
\ \Longrightarrow\ I_F(a)\text{ degree-generated at }U(40,g).
\end{gathered}
$$
In the reverse direction, if $a$ is a size-$g$ tuple, the range of $y$ is contained in that of $a$, and $a_l$ is algebraic over $F(y)$, then $a_l$ has a bounded presentation over $y$ at $U(40,g)$.
The algebraicity condition is needed only for this last conclusion.
See the [reading statement](../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L62-L64).

**A common field for exact prime-ideal realizations.**
The field-extension input w710439 is proved in [P.M82457 8–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82457.lean#L8-L61).
For a field tower $k\subseteq\Omega$, take
$$
E=\overline{\operatorname{Frac}(\Omega[X_r:r\in\mathbb R])}.
$$
The variable tuple $y_r$ in $E$ is algebraically independent over $\Omega$ by independence of the polynomial variables. The polynomial ring embeds into its fraction field, which in turn embeds into its algebraic closure.
This proves w463343.
Its injectivity as a tuple gives uncountability of $E$.
The composite algebra map supplies the required scalar tower $k\to\Omega\to E$.
Restrict the real-indexed tuple to the natural-number indices to obtain an infinite independent sequence over $\Omega$, and hence also over $k$.
The construction does not require either original field to be countable.

In w411789, let $L$ be a field, let $A$ be a finite-type domain over $L$, and let an algebraically closed extension $E/L$ contain an infinite independent sequence.
Noether normalization supplies an injective $L$-algebra map
$$
h:L[X_1,\ldots,X_s]\longrightarrow A
$$
with $A$ finite as a module over the polynomial ring.
Evaluation at the first $s$ independent coordinates gives another injective map from that ring into $E$.
The source installs both as algebra structures and uses injectivity to obtain faithful scalar actions.
The algebraically closed lifting theorem then supplies a homomorphism
$$
\phi:A\longrightarrow E
$$
over the polynomial ring.
Its restriction to the normalization ring is the specified evaluation map.
The proof checks separately that $\phi$ respects the original $L$-algebra structure.
For injectivity it considers $\ker\phi$.
Its contraction under $h$ is zero because evaluation of the independent coordinates is injective.
The finite integral domain extension over the normalization ring has the property that an ideal with zero contraction is zero, which the source invokes in the kernel argument.
Thus $\phi$ is injective, not merely a map into an algebraic closure.

In w649646 take $A=L[X_i:i\in\sigma]/p$ for an arbitrary prime ideal $p$ and finite index set $\sigma$.
It is a finite-type domain because $p$ is prime.
Apply w411789 to get an injective $\phi$ on the quotient.
Define the tuple by
$$
z_i=\phi(X_i\bmod p).
$$
Evaluation at $z$ equals the composition of the quotient algebra map and $\phi$: the two maps agree on all polynomial variables.
Hence
$$
P(z)=0\ \Longleftrightarrow\ P\bmod p=0
\ \Longleftrightarrow\ P\in p.
$$
In w154650 this argument is used over each of $k$ and $\Omega$ inside the same field $E$ constructed above.
The result realizes arbitrary prime ideals over both fields as exact evaluation kernels in $E$.
It does not merely realize the zero sets of their bounded generators.
This exactness is used when applying the self-instance of the framework condition to a realized prime.
See [reading common field and prime realizations](../Edition/P/AdditionalResults/C/CommonFieldForPrimeIdealRealizations.lean#L13-L66).

**Minimality forced by coordinate relations.**
The direct prerequisite in [P.M53140 9–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53140.lean#L9-L49) works over an arbitrary field $k$.
Let $z$ be a tuple indexed by $\kappa\sqcup\sigma$, independent on its $\kappa$ block.
For each $l\in\sigma$, let $H_l\ne0$ be a polynomial over $k$ in variables indexed by $\operatorname{Option}(\kappa)$.
The extra variable is the coordinate at $l$.
The renaming $e_l$ of e721402 sends that variable to the $l$th variable of the second block and the other variables to the first block.
It is injective (w671434).
The evaluation identity w455453 gives
$$
(\operatorname{rename}(e_l)H_l)(z)
=H_l(z_l,z|_\kappa).
$$
The separate identity w788286 evaluates the same expression by viewing $H_l$ as a polynomial in the distinguished variable with polynomial coefficients in $\kappa$.

Suppose $p$ is a prime ideal containing every $\operatorname{rename}(e_l)H_l$ and contained in $I_k(z)$.
The lemma min proves the reverse inclusion.
Let $A=k[X_{\kappa\sqcup\sigma}]/p$ and write $\pi$ for the quotient map.
Give $A$ its algebra structure over $R=k[X_\kappa]$ by the first block.
Every element of $A$ is algebraic over $R$:
constants and first-block variables lie in the image of $R$;
a second-block variable is a root of the nonzero polynomial $H_l$, regarded as a polynomial over $R$ in one variable.
The polynomial remains nonzero in $R[Z]$ because the option-variable equivalence is injective.
Its evaluation is zero in $A$ by membership of the renamed relation in $p$.
Induction on polynomial expressions and the closure of algebraic elements under addition and multiplication prove the claim for every $\pi(f)$.

Now suppose $f(z)=0$ but $f\notin p$.
Then $\pi(f)$ is nonzero in the domain $A$.
The algebraic-element divisibility lemma applied to $\pi(f)$ gives a nonzero $r\in R$ and an element $c\in A$ such that
$$
r=\pi(f)c
$$
after applying the algebra map to the left-hand side.
This does not use an integral equation or require the coordinate relation to be monic.
Lift $c$ to a polynomial $C$ in the original variables by surjectivity of the quotient.
Then $\operatorname{rename}(\mathrm{inl})r-fC$ belongs to $p$.
Since $p\subseteq I_k(z)$, evaluation gives
$$
r(z|_\kappa)=f(z)C(z)=0.
$$
Independence of the first block contradicts $r\ne0$.
Therefore $I_k(z)=p$.
In particular the evaluation kernel is minimal among primes containing the individual coordinate relations.
The lemma is used with both integer-coefficient relations mapped into $F$ and relations originally over $F$.
See [reading min](../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L14-L54).

**Coefficient descent for the full generated ideal.**
In [P.M53140 51–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53140.lean#L51-L97), let $k\subseteq E$ be a field extension.
For any $k$-linear functional $\mu:E\to k$, apply it to the coefficients of a polynomial $f$ over $E$:
$$
L_\mu(f)=\sum_{\alpha\in\operatorname{supp}f}
\mu(f_\alpha)X^\alpha.
$$
The coefficient identity w548012 holds for every exponent, including those outside the support since $\mu(0)=0$.
In particular $\operatorname{supp}L_\mu(f)\subseteq\operatorname{supp}f$, and w092504 gives
$$
\deg L_\mu(f)\le\deg f.
$$
The map is additive and commutes with multiplication by a variable, by w637150 and w187366.
For multiplication by a scalar $a\in E$ one instead has
$$
L_\mu(af)=L_{\mu\circ m_a}(f),
\qquad m_a(b)=ab.
$$
Here $m_a$ is $k$-linear.
The source does not assert that $L_\mu$ is a ring homomorphism.
For a tuple $c$ over $k$, polynomial induction using these identities proves w300726:
$$
L_\mu(f)(c)=\mu(f(\iota(c))).
$$
In the variable multiplication step the evaluated coordinate is a scalar from $k$, so it can be pulled out through $\mu$.

Let $N\subseteq k[X]$ be an ideal, and let $S\subseteq E[X]$ be a set such that $L_\mu(f)\in N$ for all $f\in S$ and all $\mu$.
The lemma v105279 extends this condition to every element of the ideal generated by $S$.
For a generator it is the hypothesis.
For sums it follows from additivity.
For a polynomial multiple, induct on the multiplying polynomial.
Scalar multiplication changes the functional to $\mu\circ m_a$, which is allowed because the hypothesis quantifies over every functional.
Multiplication by a variable preserves membership because $N$ is an ideal.
This is why a single fixed functional would not suffice for the induction.
Finally choose a linear left inverse $\lambda:E\to k$ to the coefficient-field inclusion.
Such a left inverse exists since the inclusion is an injective linear map.
For $P\in k[X]$ one then has
$$
L_\lambda(\iota_*P)=P.
$$
Consequently $\iota_*P\in (S)$ implies $P\in N$.
This statement concerns membership in the whole ideal, not only vanishing at its zero set.
See [reading coefficient functionals and descent](../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L56-L102).

**Lifting the appropriate minimal prime.**
Now suppose $k$ is algebraically closed, the variables $\tau$ are finite, and $p$ is a prime ideal minimal among primes containing the finite family $(H_l)$ under consideration.
The lemma lift in [P.M53140 99–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53140.lean#L99-L124) constructs a minimal prime $q$ of the vanishing ideal over $E$ of the common zeros of $(H_l)$, with two properties:
$$
\iota_*(p)\subseteq q,\qquad
f\in q\ \Longrightarrow\ L_\mu(f)\in p\ \text{for every }\mu.
$$
For this purpose take $q_0$ to be the vanishing ideal in $E[X_\tau]$ of the image of the $k$-valued zero locus of $p$.
By the Nullstellensatz for the prime $p$, a polynomial over $k$ is in $p$ exactly when it vanishes on that zero locus.
Use the evaluation identity for the coefficient functionals to obtain
$$
f\in q_0\quad\Longleftrightarrow\quad
L_\mu(f)\in p\quad\text{for all }\mu.
$$
The forward implication evaluates the functionals on zero.
The reverse implication uses that the linear dual of $E$ over $k$ separates points: an element on which every functional vanishes is zero.
The preceding ideal-descent lemma also implies
$$
\iota_*P\in q_0\ \Longrightarrow\ P\in p.
$$
It follows that $q_0$ is proper, since otherwise this implication applied to $1$ contradicts properness of $p$.

To prove primality, suppose $fg\in q_0$ but $f\notin q_0$.
Choose a functional $\mu$ with $L_\mu(f)\notin p$.
For any other functional $\nu$, the product $L_\mu(f)L_\nu(g)$ vanishes on the $k$-valued zero locus of $p$.
Indeed at every such point the evaluated product $fg$ is zero in the field $E$, so at least one factor evaluates to zero.
The corresponding functional of that factor is also zero.
The Nullstellensatz puts $L_\mu(f)L_\nu(g)$ in $p$.
By primality of $p$, $L_\nu(g)\in p$.
Since this holds for every $\nu$, the functional characterization gives $g\in q_0$.

All $k$-valued zeros of $p$ are common zeros of the $H_l$, so the vanishing ideal of the common $E$-valued zeros is contained in $q_0$.
Choose a minimal prime $q$ of that ideal below $q_0$.
Its contraction to $k[X_\tau]$ is prime and contains each $H_l$.
The contraction lies in $p$ by the descent implication for $q_0$.
Minimality of $p$ gives equality of this contraction with $p$, proving the first required property of $q$.
The second property follows from $q\subseteq q_0$ and the functional characterization.
The source does not require $q_0$ itself to be a minimal prime.
See [reading lift](../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L104-L129).

**A degree bound for a minimal prime of equations with arbitrary coefficients.**
The theorem w319400 in [P.M53525 22–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53525.lean#L22-L45) takes $k=F$, a family $(H_l)_{l\in\sigma}$ of polynomials on $\tau$ with $|\sigma|,|\tau|\le g$ and $\deg H_l\le g$, and a prime $p$ minimal over that family.
No size-$g$ bound on the coefficients of the $H_l$ is assumed.
Use w710439 to obtain an uncountable algebraically closed field $E$ extending $F$, and lift to $q$ by the preceding lemma.

Each support has at most $(g+1)^g$ elements by w919638.
Introduce a variable $Y_{l,\alpha}$ for each member of the disjoint union
$$
J=\coprod_{l\in\sigma}\operatorname{supp}H_l.
$$
Thus $|J|\le g(g+1)^g$.
The generic polynomials of gen in P.M53140 are
$$
G_l(Y,X)=\sum_{\alpha\in\operatorname{supp}H_l}Y_{l,\alpha}X^\alpha.
$$
They specialize to $H_l$ on putting $Y_{l,\alpha}=(H_l)_\alpha$, by w105499.
The coefficients of $G_l$ are controlled independently of the actual coefficients of $H_l$.
In the size calculation, each renamed monomial of coefficient one is first controlled at $g+2$ and then multiplied by a new variable.
The auxiliary lemma w679965 raises the polynomial size by one for this multiplication: its degree increases by at most one, and each coefficient is an old coefficient or zero.
The cardinality inequality v952775 is
$$
(g+1)(g+1)^g+2g+9\le U(1,g).
$$
After expanding the first product, this covers the variable block $J$, the variables $\tau$ and the index set of summands for each $G_l$.
The sum clause of the polynomial closure input w316072 applies at $U(1,g)$ and gives
$$
\text{size}(G_l)\le U(1,U(1,g)).
$$
The common zero set of all $G_l$ is therefore invariant under agreement on polynomials at this parameter.
Fix the coefficient variables at the actual coefficients of the $H_l$.
The fibre-ideal input w955294 applies with this fixed parameter tuple and with the uncountable field $E$.
Its conclusion on the minimal prime $q$ gives generators of total degree at most
$$
U(9,U(1,U(1,g))).
$$
Every coefficient-functional image of such a generator belongs to $p$ by lift.
Its degree does not increase under the functional.
The hierarchy inequalities in the source enlarge the displayed parameter to $U(11,g)$.
Let $N$ be the ideal generated by the elements of $p$ of degree at most $U(11,g)$.
The coefficient-functional descent lemma, applied to the generators of $q$, shows that $P\in p$ implies $P\in N$ because $\iota_*P\in q$.
The reverse inclusion is immediate from the choice of generators.
Thus $p=N$, proving the degree-generated bound.
This argument introduces coefficient variables only for the actual supports, not for the full space of polynomials of a given degree.
See [reading generic coefficient equations](../Edition/P/AdditionalResults/M/MinimalPrimeLiftingAndCoefficientDescent.lean#L131-L144) and [reading degreeGenerated_of_minimal_prime](../Edition/P/AdditionalResults/C/CoordinateSizeAndIdealGeneration.lean#L18-L50).

**The three coordinate implications.**
In [P.M53525 47–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53525.lean#L47-L85) write $z=(y,a)$.
Its evaluation kernel is prime because evaluation takes values in a field.
For the first clause, choose for each $a_l$ a nonzero integer relation $H_l$ of size $g$ on $(a_l,y)$.
The source maps it into $F[X]$ and renames the distinguished variable into the position $l$.
The map on integer coefficients is injective, so the relation remains nonzero before evaluation.
Use the polynomial closure input at $g+1$ (with the option-indexed variables and an empty auxiliary block), obtaining the algebraic coefficient size bound from its integer-map clause.
The size is enlarged to $U(1,g)$, and the injective renaming preserves that bound.
Let $E$ now be the common field supplied by w710439 for the original field $K$ and $F$.
The image of $z$ in $E$ satisfies every renamed equation because field embedding commutes with evaluation.

The common zero set of these equations is invariant under agreement at $U(1,g)$.
Apply the bounded prime-witness input w720146 to this set and the image of $z$.
It returns a prime $p$ generated in size $U(20,U(1,g))$ with
$$
p\subseteq I_F(z),
$$
and the following property (P.M33179 29). Take any tuple $z'$ in $E$
with $p\subseteq I_F(z')$. If every polynomial of size at most $U(1,g)$
that vanishes at $z'$ belongs to $p$, then $z'$ lies in the common zero set.
Here the kernel of the image of $z$ agrees with $I_F(z)$ by injectivity of $K\to E$.
Use w710439 to realize $p$ as the exact evaluation kernel of a tuple $z'$ in $E$.
The framework condition holds at $z'$ by its self-instance, so all renamed equations belong to $p$.
Apply the minimality lemma min, with the algebraically independent block $y$ of the original tuple.
It gives $p=I_F(z)$.
Thus the combined tuple $(y,a)$ has bounded evaluation kernel at $U(20,U(1,g))$.
The tuple-and-ideal closure input w314714 now applies to its projection onto $a$.
The coordinate functions are bounded rational expressions with denominator one.
This gives the tuple bound $U(35,U(20,U(1,g)))$, which the source enlarges to $U(60,g)$.
This first branch uses arithmetic coefficient size throughout.

For the second clause start instead with nonzero degree-$g$ relations $H_l$ over $F$ on $(a_l,y)$.
Their injective renamings still have total degree at most $g$.
They belong to $I_F(z)$.
The minimality lemma min shows that $I_F(z)$ is a minimal prime among primes containing these equations.
Apply w319400 directly to these renamed equations and obtain a degree-generated bound $U(11,g)$ on $I_F(z)$.
Use the degree-only coordinate-projection clause of w314714 on the second block.
This yields $U(20,U(11,g))$, which is enlarged to $U(40,g)$.
The proof does not first convert these arbitrary coefficients to bounded algebraic numbers.

The third clause starts with a size-$g$ tuple $a$, independent $y$ with range contained in the range of $a$, and a selected coordinate $a_l$ algebraic over $F(y)$.
Form the tuple $(a_l,y)$ by projection from $a$.
Each projected entry has a coordinate-polynomial expression, with denominator one; for entries of $y$ the range inclusion supplies the corresponding index of $a$.
At parameter $U(1,g)$ apply the tuple-closure clause of w314714 to get a bounded evaluation kernel for $(a_l,y)$ at
$$
h=U(35,U(1,g)).
$$
This kernel must contain a nonzero polynomial of size $h$.
Otherwise the generating set of size-$h$ elements of the kernel would consist only of zero, so the entire kernel would be zero.
The tuple $(a_l,y)$ would then be algebraically independent over $F$.
By the option-coordinate independence criterion, $a_l$ would be transcendental over $F(y)$, contrary to its assumed algebraicity.
The vanishing-tuple clause of w316072 at $h$ converts the resulting nonzero size-$h$ polynomial over $F$ into a nonzero integer relation at $U(1,h)$.
The cardinality requirement for this application is supplied by the size-$h$ tuple bound.
Finally enlarge $U(1,U(35,U(1,g)))$ to $U(40,g)$ and enlarge the bound on the number of independent coordinates to the same parameter.
This is the bounded presentation of $a_l$ over $y$ required by the third clause.

All three branches are combined in w842544, using the polynomial closure, prime-witness, fibre-ideal, tuple-closure and common-field inputs.
These are separate previously proved framework statements; the theorem does not assume the desired coordinate-size implications themselves.
In P.M69090 42 the source supplies the five preceding inputs and obtains w511577.
See [reading coordinate_size_and_ideal_bounds2](../Edition/P/AdditionalResults/C/CoordinateSizeAndIdealGeneration.lean#L52-L90).

#### Specializing valuation domination to algebraic tuples

The coordinate-size theorem also enters the proof of the valuation-specialization input w563564 in [P.M89610 62–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L62-L65).
Its proof is [P.M51661 13–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M51661.lean#L13-L53), original w347055.
Put $F=\overline{\mathbb Q}$.
Take tuples $a:\sigma\to K$ and $b:\kappa\to K$ in an $F$-field with bounded defect of $(a,b)$ at $g$.
The dimension assumption is $|\sigma|+|\kappa|\le g$.
The valuation hypothesis is domination of the maximum valuation of the coordinates of $a$ by that of $b$, for every valuation subring containing $F$.
In this statement the maximum is over the coordinates alone, without adjoining the value one.
The theorem transfers this hypothesis to algebraic tuples $(\alpha,\beta)$ satisfying inclusion of the full evaluation kernels over $F$.
It produces one positive integer $N\le U(90,g)$ for all such specializations.
The archimedean conclusion has the multiplier $N$, the finite valuation conclusion has the factor $v(N)$ on the left, and the bound on the normalized projective logarithmic height of the tuple has additive error $U(91,g)$ when $\alpha\ne0$.
The proof obtains a polynomial relation with nonzero constant coefficient for every tuple of ratios $b_l/a_i$ with $a_i\ne0$.
A general nonzero relation would not suffice for the local estimates below.

**Why the nonzero constant term exists.**

For a field of characteristic zero, write $\mathcal V(u)$ for w518530 in [P.M47174 89–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L89-L99).
This asserts that for every valuation subring containing the image of $\mathbb Q$, some coordinate of $u$ has valuation at least one.
The trivial valuation ring is included, so this assertion excludes the empty tuple.
Let $f:\mathbb Q[X_\sigma]\to L$ be evaluation at $u$.
Consider the image in the range ring of $f$ of the ideal of polynomials with zero constant term.
If that ideal image is the whole range ring, its element one has a preimage $P$ with constant term zero.
Then $1-P$ vanishes at $u$ and has constant term one.
Clear rational denominators with the nonzero integer multiplier supplied by the source.
The resulting integer polynomial still vanishes and has nonzero constant term.
If the ideal image were proper, the valuation-subring existence theorem would put its image in the nonunits of a valuation subring of $L$ containing the range ring.
That ring contains the images of every rational number, since they are evaluations of constant polynomials.
All coordinate images belong to the image ideal, as they are evaluations of variables with zero constant term.
Their valuations would all be strictly less than one.
This contradicts $\mathcal V(u)$.
Thus the source obtains an integer relation with nonzero constant term without a quantitative bound at this step.

The projection lemma [P.M47174 100–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L100-L125) preserves $\mathcal V$ while eliminating one coordinate.
Fix $j$ and a polynomial $\mu$ vanishing at the tuple $(u_k/u_j)_{k\ne j}$.
Take an integer tuple $v$ on the remaining indices with $\mu(v)\ne0$.
Then the shorter tuple $(u_k-v_k u_j)_{k\ne j}$ satisfies $\mathcal V$.
For the proof, fix a valuation ring containing the rationals and suppose all the shorter coordinates have valuation strictly below one.
If $v_O(u_j)<1$, every original coordinate also has valuation below one.
For $k\ne j$, use $u_k=(u_k-v_k u_j)+v_k u_j$ and the fact that every integer belongs to the valuation ring.
The ultrametric inequality contradicts the original domination property.
In the other case $v_O(u_j)\ge1$, so $u_j\ne0$.
Division gives $v_O(u_k/u_j-v_k)<1$ for each remaining index.
Polynomial induction proves that evaluation of every integer polynomial at the ratio tuple differs from its integer evaluation at $v$ by an element of valuation below one.
Constants give difference zero.
For addition apply the strict ultrametric bound.
For multiplication by a variable, expand the difference as a sum involving the preceding polynomial difference and the coordinate difference.
The integer evaluations and the coordinates of $v$ have valuation at most one.
This gives the strict bound for each term and hence their sum.
Apply the conclusion to $\mu$.
Its ratio evaluation is zero, so the nonzero integer $\mu(v)$ would have valuation strictly below one.
Its inverse is rational and belongs to the valuation ring.
Multiplying the strict inequality by the valuation of that inverse would give $v_O(1)<1$, a contradiction.
This proves the shorter tuple assertion without assuming in advance that $u_j$ is a unit in every valuation ring.

The bounded integer tuple used in this step comes from [P.M47174 126–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L126-L130).
A nonzero integer polynomial $\mu$ cannot vanish at every point of the product of the grids $\{0,\ldots,\deg\mu\}$.
Each grid contains strictly more points than the degree in its individual variable.
The polynomial grid uniqueness theorem therefore gives a point of nonvanishing.
Every entry at that point has absolute value at most $\deg\mu$.
This is the exact size control used for the integer coefficients of the shorter tuple.

**Extracting a suitable prime factor.**

In [P.M47174 131–151](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L131-L151), a nonzero integer polynomial $P$ vanishing at a field tuple has a prime factor $W$ vanishing there.
The proof uses unique factorization: a unit cannot evaluate to zero, and a product evaluates to zero only if one factor does.
Suppose now the tuple is written $(x,y)$ and $y$ is algebraically independent over the integers.
For a prime polynomial $W$ vanishing at $(x,y)$, the source proves that $W$ divides every integer polynomial $R$ vanishing there.
Separate the distinguished variable $x$ using the option-variable polynomial equivalence.
The prime polynomial gives a domain quotient of the univariate polynomial ring over $\mathbb Z[Y]$ by its principal ideal.
If the residue class of $R$ in this quotient were nonzero, it would be a non-zero-divisor.
It is algebraic over the parameter polynomial ring, since the quotient is generated by the root of the nonzero polynomial defining it.
The algebraic-element divisibility lemma supplies a nonzero parameter polynomial divisible by that residue class.
Map the quotient to the field by sending its root to $x$ and its parameters to $y$.
The residue class of $R$ maps to zero, and therefore the parameter polynomial maps to zero.
Independence of $y$ makes that impossible.
Thus $R$ belongs to the principal ideal and the required divisibility follows.

Apply this argument in [P.M47174 215–225](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L215-L225) to a tuple $u:\operatorname{Option}(\sigma)\to L$ satisfying $\mathcal V(u)$ whose some-coordinate subtuple is independent.
The relation with nonzero constant term obtained above proves that the full tuple is dependent.
For any nonzero vanishing polynomial $P$, choose its vanishing prime factor $W$.
This factor divides the relation with nonzero constant term.
Consequently its own constant coefficient cannot be zero.
Furthermore, if every polynomial $p_i$ has zero constant coefficient, then
$$
\operatorname{constantCoeff}(W(p_i))=\operatorname{constantCoeff}(W)\ne0.
$$
Indeed the constant-coefficient homomorphism commutes with substitution, and each substituted constant coefficient is zero.
The factor need not be the whole original polynomial $P$; extracting it is essential to preserve the nonzero constant term.

The estimate [P.M47174 251–305](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L251-L305) controls the coefficient sum of a factor.
If $P\ne0$, $W\mid P$, and $\deg P\le e$, put $D=(e+1)^{|\sigma|}$.
The bound proved is
$$
\|W\|_1\le 2^{3D}\|P\|_1,
\qquad \|Q\|_1=\sum_m|Q_m|.
$$
Choose an enumeration of the variable type and substitute $X^{(e+1)^i}$ for the variable indexed by $i$.
On the supports of degree-at-most-$e$ polynomials the resulting exponents are distinct, by uniqueness of base-$(e+1)$ digit representations.
They all belong to the range of length $D$.
The coefficient formula for the substituted polynomial is the sum over original exponents mapping to the given exponent.
On the bounded support this sum consists of the original coefficient alone.
The support of the substituted polynomial has size at most $D$.
The same digit injection bounds the original support by $D$.
Since total degree of a divisor of a nonzero polynomial cannot exceed the original degree, these facts apply to $W$ as well as $P$.
The substituted $P$ is nonzero because its nonzero coefficients survive.
Write $P=WQ$.
The substituted $Q$ is nonzero by multiplicativity and the nonvanishing of the substituted $P$.
The Mahler measure of a nonzero integer polynomial is at least one.
By multiplicativity, the Mahler measure of the substituted $W$ is at most that of the substituted $P$.
The latter is at most $D\|P\|_1$, using its support count and the triangle bound on each coefficient.
The coefficient bound in terms of Mahler measure and a binomial coefficient bounds each substituted coefficient of $W$ by $2^D D\|P\|_1$.
Transfer this bound to each original coefficient by the digit identity.
Summing at most $D$ of these bounds and using $D\le2^D$ gives the stated $2^{3D}$ factor.
This is why the degree bound on the factor alone is not the only quantitative information used in the next lemma.

**The quantitative induction for a constant-term certificate.**

The structural data w889322 in [P.M19391 37–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19391.lean#L37-L38) are given in a field of characteristic zero.
The parameter tuple $y$ is algebraically independent over $\mathbb Q$, $|\tau|+|\kappa|\le g$, and each entry of $w$ has an integer algebraic presentation of size at most $g$ over $y$.
The dependence theorem [P.M70710 59–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L59-L70) supplies a nonzero integer relation for a tuple $u$ of bounded rational expressions in $w$ with $|\sigma|\le g$ that is algebraically dependent over $\mathbb Z$.
If the structural budget is $g$ and the rational-expression budget is $k>g$, its size is bounded by the certificate bound w429958 at $(3g,k+2)$.
The proof of that input uses the dimension bound for a tuple of rational expressions in the algebraic extension of the independent parameter field.
It first adjoins an independent subfamily of parameters to the dependent tuple until the larger tuple exceeds the parameter transcendence degree.
The bounded elimination result then gives a relation in the combined variables.
The selected parameters are algebraically independent over $\mathbb Z[u]$ by [P.M47174 71–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L71-L72).
Consequently, when we separate their variables, each coefficient vanishes at $u$. A nonzero coefficient polynomial gives the required relation.
In the following induction this dependence theorem is used with its original size bound, not an unrestricted dependence assertion.

In [P.M43937 10–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43937.lean#L10-L34), put
$$
H=8(3g+2)^3+1.
$$
The numerical estimate w609506 shows that the certificate bound w429958 at $(3g,k+2)$, plus $k+1$, is at most $k^H$ when $3g+5\le k$.
The base in the definition of the certificate bound is $(k+2)+3g+3=k+3g+5$. Since $3g+5\le k$, it is at most $2k\le k^2$.
The remaining sum is absorbed by multiplying the larger power by $k$.
Let $p_i$ be integer polynomials in the $w$ variables of size at most $k$ and zero constant coefficient.
Assume the evaluations $u_i=p_i(w)$ satisfy $\mathcal V(u)$.
In the case of an option-indexed tuple with independent some-coordinate evaluations, the previous prime-factor theorem gives full dependence.
Apply the quantitative dependence theorem to the evaluations, viewed as rational expressions with denominator one.
This supplies a nonzero vanishing polynomial $P$ of the stated certificate size.
The preceding factor theorem produces $W\mid P$ vanishing on $u$ such that substitution of the $p_i$ into $W$ has nonzero constant term.
The factor coefficient estimate and $\deg W\le\deg P$ bound the size of $W$ at
$$
3(K+1)^{|\operatorname{Option}(\sigma)|}+K,\qquad K=k^H.
$$
For size $s$, the total degree is at most $s$ and the sum of the absolute values of the coefficients is at most $2^s$.
The integer-polynomial substitution estimate applies to $W$ and the $p_i$.
The source's tower inequalities place the resulting size within $T(8,K)$.
The composite polynomial vanishes at $w$ by composition of evaluation.
Its constant coefficient is nonzero by the prime-factor conclusion.
This is the independent-subtuple branch of the induction.

The complete induction in [P.M43937 35–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43937.lean#L35-L61) uses the number $n$ of polynomials $p_i$.
Its conclusion is a relation in the $w$ variables at budget $T(8,k^{H^n})$, vanishing at $w$ and with nonzero constant coefficient.
The initial conditions include $n\le g$, $3g+5\le k$, and the zero constant coefficient of every $p_i$.
At $n=0$, applying $\mathcal V$ to the top valuation subring would produce an index in the empty type.
For $n+1$, use the same valuation ring to choose an index $j$.
The complement of this index has cardinality $n$, by the option/complement equivalence.
Test whether the ratios $p_i(w)/p_j(w)$ for $i\ne j$ are algebraically independent over $\mathbb Z$.
If they are, the transcendence-degree argument in P.M47174 226–231 gives an index $j'$ such that the evaluations with that coordinate omitted are independent.
Reindex the tuple by the option/complement equivalence for $j'$.
Apply the independent-subtuple result at the current budget.
Monotonicity increases its bound $T(8,k^H)$ to $T(8,k^{H^{n+1}})$.

If the ratio tuple is dependent, use the quantitative dependence result to obtain a nonzero integer polynomial $\mu$ vanishing on it.
For nonzero denominator, the rational-expression certificates are provided by the numerator $p_i$ and denominator $p_j$.
The source also treats a zero denominator explicitly, using the zero numerator and denominator one for the value zero under the field division convention.
The bounded grid lemma chooses integers $v_i$ with $|v_i|\le\deg\mu$ and $\mu(v)\ne0$.
Replace the polynomial family by
$$
p'_i=p_i-C(v_i)p_j,\qquad i\ne j.
$$
Every new polynomial has zero constant coefficient, since both original polynomials did.
The product and subtraction bounds, followed by w609506, give size at most $k^H$.
The valuation projection lemma proves $\mathcal V$ for the evaluations of this shorter family.
Invoke the induction hypothesis at the new budget $k^H$.
The identity $(k^H)^{H^n}=k^{H^{n+1}}$ gives exactly the asserted bound for this step.
Thus no extra iteration is inserted in the dependent branch.

In [P.M43937 63–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43937.lean#L63-L69), specialize to the family of coordinate variables $p_i=X_i$, with $k=3g+5$.
The structural-data hypothesis gives $|\kappa|\le g$.
Each variable has zero constant coefficient and the initial integer size bound.
The original valuation property is precisely that for their evaluations.
Apply the induction and use the tower and power comparison in lines 67–69 to obtain a polynomial at size $T(20,g)$.
This proves w095070, the bounded valuation-integral-relation input used in P.M51661.
It retains the nonzero constant coefficient in addition to the vanishing identity.

**Transporting integer ratio relations through the full evaluation kernel.**

For [P.M84046 8–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L8-L31), take a distinguished index $i$ and an index map $e$ selecting the numerator coordinates.
For any integer polynomial $R$, induction constructs an exponent $n$ and a polynomial $P$ over the base field such that, on every tuple $z$ with $z_i\ne0$,
$$
P(z)=z_i^n R((z_{e(l)}/z_i)_l).
$$
For a constant use exponent zero.
For addition of two relations with exponents $n,m$, use exponent $n+m$ and multiply their numerators by the missing powers of $X_i$.
For multiplication by a variable increase the exponent by one and multiply the cleared polynomial by the selected numerator variable.
The identity follows by cancellation of the nonzero denominator.
The specialization lemma spec assumes inclusion of the evaluation kernels of $z$ and $z'$.
If $z'_i\ne0$ then $z_i\ne0$, since otherwise $X_i$ would vanish at both.
Given a ratio relation at $z$, its cleared polynomial vanishes at $z$.
Kernel inclusion transfers that vanishing to $z'$.
Cancel the nonzero factor $(z'_i)^n$ to recover the same integer relation on the specialized ratio tuple.
The constant coefficient of $R$ is unchanged.
The proof uses inclusion of the full evaluation kernels, not merely agreement of bounded tests.

**From a nonzero constant coefficient to local inequalities.**

In [P.M84046 33–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L33-L57), fix a valuation ring $O$ of a field and a positive integer $N$ whose image is nonzero.
Suppose the constant coefficient of $P$ divides $N$ and $P(t)=0$.
Assume for contradiction that all coordinate valuations are strictly below $v_O(N)$.
Every integer has valuation at most one, and $v_O(N)\le1$.
Polynomial induction proves simultaneously that $v_O(Q(t))\le1$ and
$$
v_O(Q(t)-Q(0))<v_O(N)
$$
for every integer polynomial $Q$.
For constants the difference is zero, strictly below the positive value of $N$.
For addition use the weak and strict ultrametric inequalities respectively.
For multiplication by a variable the evaluated product is strictly below $v_O(N)$, using the weak bound for the preceding factor and the hypothesis on the coordinate.
Its constant coefficient is zero.
Apply the strict bound to $P$.
Since $P(t)=0$, the result is $v_O(P(0))<v_O(N)$.
Divisibility expresses $N=P(0)m$ with integer $m$.
The valuation of $m$ is at most one, contradicting the strict inequality.
Hence some coordinate satisfies $v_O(t_l)\ge v_O(N)$.

For an archimedean absolute value $|\cdot|$ agreeing with ordinary absolute value on the integers, [P.M84046 59–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L59-L85) gives a different estimate.
Suppose $\|P\|_1\le N$, $P(0)\ne0$, and $P(t)=0$.
If $N|t_l|<1$ for every coordinate, then $|t_l|\le1$ since $N\ge1$.
Every nonconstant monomial has a variable with positive exponent.
The product of the other factors has absolute value at most one, and the selected power is at most the selected coordinate's absolute value.
Thus $N$ times the absolute value of each nonconstant monomial is at most one.
Separate the constant term from the vanishing evaluation and apply the triangle inequality.
This gives $N|P(0)|\le\sum_{m\ne0}|P_m|$.
But the right side is at most $N-|P(0)|$, while $|P(0)|\ge1$.
This is impossible.
Some coordinate therefore satisfies $1\le N|t_l|$.

The combined lemma both in [P.M84046 87–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84046.lean#L87-L111) applies these estimates to a tuple of ratios for each nonzero $\alpha_i$.
Assume the integer relations have coefficient sums at most $G$ and nonzero constant coefficients.
Use the common integer $N=G!$.
The absolute constant coefficient of each relation is positive and at most $G$, so it divides $G!$.
Also $G\le G!$, which permits the same integer in the archimedean estimate.
The integer is nonzero in characteristic zero.
At an infinite place the absolute value on integer scalars is the ordinary absolute value, by the embedding formula for that place.
For each nonzero $\alpha_i$, the archimedean estimate gives an index $l$ with $|\alpha_i|\le N|\beta_l|$ after multiplying by the denominator.
For a zero $\alpha_i$ the inequality with the maximum is immediate.
Taking the supremum over $i$ gives the archimedean conclusion.
For an arbitrary valuation subring the divisibility estimate instead yields $v_O(N)v_O(\alpha_i)\le v_O(\beta_l)$.
The finite supremum over $i$ gives the valuation conclusion, using a separate zero-coordinate case and the fact that multiplication preserves order.
The argument does not assume that the valuations of the integers are all one for these specialized finite places.

**Assembly with the exact uniform budgets.**

The final proof in [P.M51661 13–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M51661.lean#L13-L53) starts by choosing a transcendence basis $y$ from the coordinates of $(a,b)$.
The auxiliary matroid-basis construction in P.M84046 133–142 ensures the index cardinality is at most $|\sigma|+|\kappa|$.
It gives independence over $F$, containment of the range in the full coordinate range and algebraicity of each coordinate over $F(y)$.
The third coordinate-size implication applies at $U(1,g)$, which admits both the combined tuple and the basis index type.
It yields bounded algebraic presentations of all the coordinates at $U(40,U(1,g))=U(41,g)$.
Characteristic zero follows from the embedding of $F$ into $K$.
For a fixed $i$ with $a_i\ne0$, the ratios $b_l/a_i$ are bounded rational expressions in the original tuple: use the corresponding two coordinate-variable polynomials as numerator and denominator.
The integer relation-elimination input P.M69567 62–83 converts these into bounded algebraic presentations over the same independent parameters at $T(20,U(41,g))$.

The valuation assumption in the framework ranges over valuation subrings containing $F$.
To use the certificate theorem, fix any valuation subring containing $\mathbb Q$.
By P.M84046 121–128, the image of $F$ lies in that subring: each element is integral over the rational field, hence over the subring, which is integrally closed.
The original domination assumption applies.
Since $a_i\ne0$, its valuation is positive.
The finite maximum of the valuations of $b$ is at least that positive value.
A coordinate realizes the required inequality, as in P.M84046 113–119.
Dividing by $v_O(a_i)$ gives $1\le v_O(b_l/a_i)$.
Thus the ratio tuple satisfies $\mathcal V$.
Independence of the parameter tuple over $\mathbb Q$ follows by restricting scalars from $F$ (P.M84046 130–131).
Apply w095070 with the structural budget $T(20,U(41,g))$.
For each nonzero $a_i$ the resulting relation has size
$$
T(20,T(20,U(41,g)))\le U(43,g).
$$
It vanishes on the ratio tuple and has nonzero constant coefficient.
The inequality is obtained by two applications of the tower-to-uniform-bound comparison, at indices 41 and 42.

Put $G=2^{U(43,g)}$ and $N=G!$.
The integer-polynomial size predicate bounds the coefficient sum by $G$.
The factorial estimate at line 34 gives $2N\le U(44,g)$.
Monotonicity then gives $N\le U(90,g)$, and factorial positivity gives $N>0$.
For any algebraic specialization with the required kernel inclusion and $\alpha_i\ne0$, the specialization lemma ensures $a_i\ne0$ and transfers its integer relation to the specialized ratios.
The coefficient sum bound and nonzero constant term survive unchanged.
Apply both to all the specialized ratios.
This proves the two local conclusions with the single chosen $N$, independently of the specialization.

For the final bound on normalized projective logarithmic height, defined in [P.M80446 21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80446.lean#L21-L22), assume $\alpha\ne0$.
The source applies the local-to-global theorem w200416 in [P.M04073 134–141](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04073.lean#L134-L141) with the unit family and the auxiliary exponents both zero.
The archimedean and finite-place hypotheses reduce exactly to the two inequalities just proved.
The extra terms multiplied by the zero exponents vanish, leaving the inequality between the images of the heights in the extended nonnegative reals with additive error $2\log N$.
The height on the right is nonnegative, as is $\log N$.
This permits conversion back to the real inequality.
Using $\log N\le N$ and $2N\le U(44,g)\le U(91,g)$ gives the stated additive error.
The source does not claim that the original function-field valuations themselves equal the arithmetic valuations of the specialization.
It transfers their domination through integer polynomial certificates.
This is the input assembled at P.M69090 44, with the coordinate-size theorem as its only explicit argument.

See the [reading denominator clearing and local estimates](../Edition/P/AdditionalResults/L/LocalBoundsFromPolynomialRelations.lean#L14-L152),
[quantitative relation induction](../Edition/P/AdditionalResults/B/BoundedValuationRelations.lean#L16-L75),
and [specialization assembly](../Edition/P/AdditionalResults/V/ValuationBoundsUnderSpecialization.lean#L19-L59).

### Bounded generators of linear relations and support-preserving coefficient replacement

The next arithmetic input is w013658 in [P.M89610 58–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L58-L61), obtained from w082931 in P.M22779.
Write $F=\overline{\mathbb Q}$ and let $K/F$ be an arbitrary field extension.
The first assertion applies to a tuple $a\in K^\sigma$ of size $g$ in the evaluation-kernel sense.
If $c\in F^\sigma$ satisfies $\sum_i c_i a_i=0$, it belongs to the $F$-linear span of vectors satisfying that same relation whose entries are all exceptional at $U(30,g)$.
It is a statement about generators of a vector space, not an assertion that the coefficients of every vector in that space are bounded.
The second assertion concerns a polynomial $P\in F[X_\sigma]$ of total degree at most $g$.
The joint tuple consisting of $P(a)$ and $a$ is assumed to have size $g$.
The conclusion is a polynomial $P'$ satisfying
$$
\operatorname{supp}P'\subseteq\operatorname{supp}P,\qquad
P'(a)=P(a),\qquad \mathcal B_{U(70,g)}(P').
$$
By [P.M33179 18–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33179.lean#L18-L25), $\mathcal B_h$ (v071449) requires total degree at most $h$ and every coefficient exceptional at $h$.
The joint tuple is indexed by $\mathrm{Option}\,\sigma$, so its size-$g$ condition w179820 also requires $|\sigma|+1\le g$.
Neither the original coefficients of $P$ nor its value are assumed exceptional at $g$.
Both assertions have the common cardinality hypothesis $|\sigma|+|\kappa|\le g$; the auxiliary index type $\kappa$ is retained from the framework quantifier.
See the [reading statement](../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L64-L67).
The proof uses the earlier equivalence-extension and invariant-subspace inputs, w126738 and w955294, and the following elementary calculus.

#### The calculus of bounded tests and coordinate embeddings

In [P.M99259 13–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L13-L25), increasing a polynomial size parameter preserves both its degree condition and its exceptional-coefficient conditions.
A boundedly generated evaluation ideal is therefore still boundedly generated at every larger parameter.
The argument w020736.le explained above allows containment of an entire ideal to be tested on all of its bounded members.
In contrast, w009786 uses only the degree condition: from arithmetic bounded generation one obtains degree generation, but the reverse implication is not part of this lemma.
Increasing the parameter of a bounded-degree algebraic presentation retains its nonzero witness and its evaluation identity.
Increasing the parameter of a bounded tuple retains both its coordinate count and its ideal-generation property.
For a rational expression, monotonicity increases the bounds on the same numerator and denominator; it preserves the nonzero denominator and the equation relating the expression to the element.

The comparison lemmas in [P.M99259 26–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L26-L40) use the relation $z\sim_h z'$ defined by agreement on the zeros of all $\mathcal B_h$ polynomials.
The implication $z\sim_{h'} z'\Rightarrow z\sim_h z'$ for $h\le h'$ restricts the test family by the polynomial monotonicity lemma.
Symmetry reverses each equivalence of vanishing conditions.
Transitivity composes those equivalences for the same polynomial, including when the three tuples lie in different field extensions.
For an $F$-algebra embedding $j:K\to K'$, evaluation at $j\circ z$ agrees with $j$ applied to evaluation at $z$.
Since $j$ is injective, zero is preserved and reflected, giving w943200.map.
Thus $z\sim_h j\circ z$ at every parameter.
Invariance of a subset under $\sim_h$ likewise implies invariance under $\sim_{h'}$ for $h'\ge h$.
These directions are important: increasing the parameter makes the equivalence stronger, not weaker.

The separate predicate w997872 for an ideal $p$ and a tuple $z$ means
$$
p\subseteq I_F(z),\qquad
\forall Q\in I_F(z),\quad \mathcal B_h(Q)\Rightarrow Q\in p.
$$
Weakening the parameter retains the first inclusion and weakens the quantifier in the second.
If two tuples satisfy this predicate with the same $p$ and parameter, they are equivalent at that parameter by w997872.w942729.
Indeed a bounded polynomial vanishing at the first tuple belongs to $p$ and therefore vanishes at the second; exchange the tuples for the reverse implication.
Every tuple satisfies the predicate for its own evaluation ideal, as both inclusions are then reflexive.
No equality of the full evaluation ideals of the two tuples is required.
The proof of invariance of the zero set of a boundedly generated ideal, w020736.w309973, uses the same restriction to bounded tests.
If $I\subseteq I_F(z)$ and $z\sim_h z'$, every size-$h$ member of $I$ vanishes at $z'$, and w020736.le gives $I\subseteq I_F(z')$.
The valuation comparison predicate w734571 has a corresponding weakening lemma for pairs of bounded polynomials; it is not needed to compare coefficients in w082931.
See [reading monotonicity and comparison lemmas](../Edition/P/AdditionalResults/B/BoundedPolynomialMonotonicity.lean#L19-L46).

For the coefficient estimates in [P.M99259 41–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L41-L56), w431187 is the consequence of the earlier exceptional-number theorem that any integer $m$ with $|m|<h$ gives an exceptional scalar at $h$.
The source starts with the certificate bound at $|m|+1$ and uses monotonicity.
In particular $0$ is exceptional for $1\le h$ and $1$ for $2\le h$.
For a monomial $cX^\nu$, assume $1\le h$, $c$ exceptional at $h$, and $\deg\nu\le h$.
Its total degree is at most $\deg\nu$.
At exponent $\nu$ its coefficient is $c$ and at every other exponent the coefficient is zero.
This proves w229669, including the case $c=0$.
Taking the zero exponent yields the bounded constant-polynomial lemma.
Taking the appropriate single-variable exponent and coefficient one yields w913296.
The latter requires $2\le h$; the proof does not assign size one to an algebraic-coefficient variable at every parameter.

Renaming variables along an injection preserves the polynomial size at positive parameter, by w876644.
For every target exponent there are two cases.
If it is the image of an exponent $\nu$ under the variable injection, the coefficient of the renamed polynomial equals the old coefficient at $\nu$.
Injectivity is used for this coefficient identity.
If it is not an image, its coefficient is zero.
The total degree cannot increase under renaming.
The positive parameter ensures that the zero coefficients introduced in the second case satisfy the exceptional-number condition.
This same-size conclusion is stronger than the general polynomial-closure estimate for arbitrary renamings, since noninjective renamings can add coefficients.
For $h\ge 2$, w858610 and w677186 represent bounded polynomial evaluations and coordinates by rational expressions with denominator one.
See [reading constants, monomials and renaming](../Edition/P/AdditionalResults/B/BoundedPolynomialMonotonicity.lean#L47-L62).

#### Finite sums of unit monomials

The lemma w530893 in [P.M22779 12–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L12-L17) takes a finite index type $\tau$ and a family $M_i=X^{\nu_i}$ of coefficient-one monomials on $\sigma$.
Assume $\deg M_i\le h$ for every $i$ and $|\tau|<h$.
The total-degree bound for a finite sum gives $\deg(\sum_i M_i)\le h$.
For any exponent $\alpha$, the coefficient of the sum is the integer
$$
n_\alpha=\big|\{i\in\tau:\nu_i=\alpha\}\big|.
$$
This follows by expanding coefficients of the sum and evaluating each coefficient of a monomial as a zero-one indicator.
The coefficient computation does not require the exponents $\nu_i$ to be distinct.
The inequality $0\le n_\alpha\le|\tau|<h$ puts this scalar in the exceptional set at $h$ by w431187.
In particular it also covers exponents absent from the family, for which $n_\alpha=0$.
The result is $\mathcal B_h(\sum_i M_i)$ with no invocation of the general sum-closure budget $U(1,h)$.
This sharper conclusion is specific to a sum of unit monomials and its strict count bound.

In w839670, [P.M22779 18–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L18-L21), take the index type Bool of cardinality two.
The two monomials are one and $X_i$.
Their degrees are bounded by $h$ when $3\le h$, and the strict inequality $2<h$ meets the count hypothesis.
The preceding sum lemma gives $\mathcal B_h(X_i+1)$.
The source will use this exact polynomial as the test preserving the coefficient $-1$, rather than normalize a coefficient by a new division operation.
See [reading the monomial sum and linear test](../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L18-L27).

#### Invariance of the coefficient vectors of a vanishing combination

In [P.M22779 23–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L23-L38), w309973 fixes $a\in K^\sigma$ and assumes that $I_F(a)$ is generated by its size-$h$ members.
Let $M_i$ be unit monomials on $\sigma$ indexed by a finite type $\tau$, with
$$
\deg M_i<h,\qquad |\tau|+|\sigma|<h.
$$
For $c\in F^\tau$ write $R_c(X)=\sum_i c_iM_i(X)$.
The set to be proved invariant at $U(9,h)$ is
$$
S=\{c\in F^\tau:R_c(a)=0\}.
$$
It is a subset of the coefficient space over $F$, even though $a$ itself is a tuple in the extension $K$.
The extension theorem will be applied inside $F$, not inside the possibly non-algebraically-closed field $K$.

Introduce the joint polynomial in coefficient variables $C_i$ and point variables $X_j$:
$$
R(C,X)=\sum_i C_i\,\operatorname{rename}_{\mathrm{inr}} M_i.
$$
The renaming places the original variables in the second block.
Multiplication by $C_i$ increases the total degree by at most one.
Each product is still a unit monomial, by the multiplication rule for monomials, since both coefficients are one.
The hypotheses give degree at most $h$ and $|\tau|<h$.
The sum lemma therefore proves $\mathcal B_h(R)$.
The evaluation identity in line 28 is
$$
R(c,z)=R_c(z)\qquad(z\in F^\sigma).
$$
It follows from the rules for evaluation of sums, products, scalar multiples and renamed polynomials.
The identity is valid for every choice of the coefficient tuple, including one with zero entries.

Suppose $c\in S$ and $c\sim_{U(9,h)}c'$.
We must prove $R_{c'}\in I_F(a)$.
This ideal is prime as the kernel of evaluation into a field, and hence radical.
By the Nullstellensatz over the algebraically closed field $F$, it suffices to prove that $R_{c'}$ vanishes at every $F$-valued common zero of $I_F(a)$.
This step allows the argument to use point tuples over $F$ even when the original tuple $a$ is not over $F$.
Fix such a zero $z\in F^\sigma$.
Use the equivalence extension w126738 with the coefficient tuple $c'$ on the source side, the tuple $c$ on the target side, and the additional tuple $z$.
The cardinality condition holds by the strict bound in the hypothesis.
The source uses symmetry of the given equivalence.
The extension supplies $w\in F^\sigma$ such that
$$
(c',z)\sim_h(c,w).
$$
There is no requirement that $w=z$, or that the original full evaluation ideals of $c,c'$ coincide.

Let $Q\in I_F(a)$ satisfy $\mathcal B_h(Q)$.
Rename its variables into the second block; the injection preserves $\mathcal B_h$ by w876644, and positivity of $h$ follows from the strict cardinality inequality.
Since $z$ is a common zero of $I_F(a)$, this renamed polynomial vanishes at $(c',z)$.
By equivalence it vanishes at $(c,w)$.
The evaluation identity for renaming gives $Q(w)=0$.
This proves membership in $I_F(w)$ for every bounded member of $I_F(a)$.
The bounded-generation hypothesis and w020736.le give
$$
I_F(a)\subseteq I_F(w).
$$
As $c\in S$, the polynomial $R_c$ belongs to $I_F(a)$.
The inclusion just proved implies $R_c(w)=0$.
Crucially, $R_c$ need not itself have bounded coefficients: it is the joint polynomial $R(C,X)$ that is bounded.
Thus $R(c,w)=0$ by its evaluation identity.
Transfer this zero using the other direction of the bounded equivalence of joint tuples.
We obtain $R(c',z)=0$ and therefore $R_{c'}(z)=0$.
The argument works for every $z$ in the zero locus of $I_F(a)$.
The radical equality puts $R_{c'}$ in $I_F(a)$, establishing membership of $c'$ in $S$.
This is the full invariance assertion w673381 at $U(9,h)$.
See [reading sectionDefect_of_kernelConsequences](../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L29-L44).

#### The two cardinality estimates

The arithmetic allowance in [P.M22779 39–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L39-L46) is
$$
(g+1)^g+2g+9\le U(1,g).
$$
The proof v952775 uses the indexed tower rules at base $T(0,U(0,g))$.
The parameter $g$ is bounded at every indexed level by monotonicity and the inequality $g\le T(0,U(0,g))$.
The power rule is applied to the base $g+1$ and exponent $g$.
The addition rules combine the resulting power with $g+g+9$; the resulting indexed bound is at level four.
The conversion w839805 at $c=0$, tower index four, bounds it by $U(1,g)$.
Write $h=U(1,g)$ for the remainder of the proof.
In particular $h$ is positive, larger than $g+1$, and larger than the monomial count plus the tuple counts and the extra option indices below.
These strict inequalities are obtained from the displayed allowance, not from assuming that $g$ itself is large.

For v928440, suppose $P$ has total degree at most $g$ and $|\sigma|\le g$.
Each exponent $\alpha$ in its support is sent to the function $\sigma\to\operatorname{Fin}(g+1)$ whose value at $i$ is $\alpha_i$.
Indeed the exponent in the support is bounded by the degree in that variable, which is at most the total degree.
Equality of the images implies equality of every coordinate of the exponents, hence equality of the finitely supported exponents and of the support elements.
This defines an injection.
The function space has cardinality $(g+1)^{|\sigma|}$, so
$$
|\operatorname{supp}P|\le(g+1)^{|\sigma|}\le(g+1)^g.
$$
The second inequality uses $|\sigma|\le g$ and positivity of $g+1$.
The source counts possible exponent vectors in a box; it does not claim all vectors in that box have total degree at most $g$.
The larger box is sufficient for the auxiliary-variable count.
This bound also holds for the zero polynomial, whose support is empty.
See [reading the growth and support estimates](../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L45-L52).

#### The generators of a linear relation space

For the first branch of w082931 in [P.M22779 48–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L48-L58), assume the bounded tuple hypothesis at $g$.
Let $V=\ker L_a$, where $L_a:F^\sigma\to K$ is the $F$-linear map $c\mapsto\sum_i c_i a_i$.
Use the unit-monomial family $M_i=X_i$.
For every $c$, evaluation of $\sum_i c_iX_i$ at $a$ is exactly $L_a(c)$ by the sum and scalar evaluation rules.
Consequently membership in $V$ is the vanishing condition of w309973.
The bounded-generation hypothesis increases from $g$ to $h$.
The family has degree one and the two index blocks have combined count $2|\sigma|$.
The allowance gives $1<h$ and $2|\sigma|<h$.
Thus $V$ is invariant at $U(9,h)$.
Apply the subspace clause of w955294 to $V$ over $F$ at that parameter.
The framework's cardinality condition is satisfied because $|\sigma|+|\kappa|\le g\le h\le U(9,h)$.
The field $F$ is algebraically closed, as required by the framework.
The subspace theorem returns the equality
$$
V=\operatorname{span}_F
\{c'\in V:\forall i,\ c'_i\text{ exceptional at }U(15,U(9,h))\}.
$$
This use of w955294 is its subspace clause, not its bound for the generators of vanishing ideals over an uncountable field.
Using $U(a,U(b,g))=U(a+b,g)$ gives the coefficient budget $U(25,g)$.
The source enlarges it to $U(30,g)$ through the two uniform-composition comparisons with inner budget $U(10,g)$.
Monotonicity of exceptional coefficients gives inclusion of the smaller generating set in the one with the stated bound.
Monotonicity of span therefore proves the first assertion for the given vector $c\in V$.
The argument makes no boundedness claim about arbitrary scalar coefficients used in expressing $c$ as a linear combination.
See [reading the linear relation clause](../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L54-L64).

#### Replacing polynomial coefficients while fixing the evaluated value

For the second branch in [P.M22779 59–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22779.lean#L59-L89), let $b=P(a)$ and $S=\operatorname{supp}P$.
The bounded-generation hypothesis now belongs to the evaluation ideal of $t=(b,a)$, indexed by $\operatorname{Option}(\sigma)$.
It does not need to hold separately for $a$.
Take a family of monomials indexed by $\operatorname{Option}(S)$:
$$
M_{\mathrm{none}}=X_{\mathrm{none}},\qquad
M_{\mathrm{some}(\alpha)}
=\operatorname{rename}_{\mathrm{some}}(X^\alpha).
$$
The first monomial records the evaluated value $b$.
The second family contains only monomials from the original support, so no new exponent can be introduced later.
They have coefficient one; the degree of the first is one and the degrees of the remaining monomials are at most $g$.
Thus every degree is strictly less than $h$.
The total of the two index-block sizes in w309973 is
$$
(|S|+1)+(|\sigma|+1)\le(g+1)^g+g+2<h.
$$
Together with the increased bounded-generation hypothesis this verifies the invariance lemma for the coefficient space of the family.

For a coefficient vector $c:\operatorname{Option}(S)\to F$, define
$$
P_c(X)=\sum_{\alpha\in S}c_{\mathrm{some}(\alpha)}X^\alpha.
$$
The evaluation identity in lines 60–66 is
$$
\left(\sum_o c_o M_o\right)(t)=c_{\mathrm{none}}b+P_c(a).
$$
To see the identity as in the source, split the sum into its distinguished index and the sum over the support.
The first term evaluates to $c_{\mathrm{none}}b$ by evaluation of the variable.
In the second term, evaluation after renaming by some equals evaluation at $a$.
Multiplying the unit monomial by its coefficient is exactly the monomial with that coefficient.
The map rules for scalar multiples and finite sums give the remaining identity.
Denote by $W$ the set of coefficient vectors for which this expression is zero.
The invariance lemma just proved shows that $W$ is invariant at $U(9,h)$.

Define the original coefficient vector $c^0$ by
$$
c^0_{\mathrm{none}}=-1,\qquad
c^0_{\mathrm{some}(\alpha)}=P_\alpha.
$$
Expansion of $P$ over its support gives $P_{c^0}=P$.
Hence $c^0_{\mathrm{none}}b+P_{c^0}(a)=-b+P(a)=0$.
In particular $c^0\in W$ even though its coefficients may have no given arithmetic bound.
Use the bounded-representative clause of w126738 over the algebraically closed field $F$, at parameter $H=U(9,h)$.
Its cardinality condition is $|\operatorname{Option}(S)|+|\kappa|\le H$.
The support count and $|\kappa|\le g$ imply this condition since $(g+1)^g+1+g<h\le H$.
It gives $c\in F^{\operatorname{Option}(S)}$ such that
$$
c^0\sim_H c,\qquad
c_o\text{ exceptional at }U(9,H)\quad\text{for all }o.
$$
The invariance of $W$ gives $c\in W$.
At this point its defining relation is $c_{\mathrm{none}}b+P_c(a)=0$, but the coefficient $c_{\mathrm{none}}$ has not yet been identified.
The representative must retain the special value $-1$ in order to give the exact evaluation rather than a scalar multiple.

Apply the bounded test $X_{\mathrm{none}}+1$, whose size bound at $H$ follows from $3\le H$ and w839670.
Its evaluation at $c^0$ is zero.
Equivalence implies that its evaluation at $c$ is zero as well.
This yields $c_{\mathrm{none}}=-1$ exactly.
Consequently the relation defining membership of $c$ in $W$ becomes $-b+P_c(a)=0$.
Thus $P_c(a)=P(a)$.
The proof has not divided by $c_{\mathrm{none}}$, so there is no extra inverse or multiplication budget for the new coefficients.

Finally calculate the coefficients of $P_c$ at every exponent $\nu$:
$$
(P_c)_\nu=
\begin{cases}
c_{\mathrm{some}(\langle\nu,\nu\in S\rangle)},&\nu\in S,\\
0,&\nu\notin S.
\end{cases}
$$
For $\nu\in S$, in the finite coefficient sum the summand indexed by the corresponding support element is the only possible nonzero term.
Any different index has a different exponent because the support type is a subtype of the exponent type.
For $\nu\notin S$, every summand has coefficient zero.
This proves the identity cf in lines 79–83.
If a member of $\operatorname{supp}P_c$ were not in $S$, this identity would force its coefficient to be zero, contradicting support membership.
Therefore $\operatorname{supp}P_c\subseteq S$.
The total degree of $P_c$ is at most that of $P$ by the support inclusion; in particular the original bound $g$ is retained, not merely the larger size bound.
For an exponent in $S$, the coefficient of $P_c$ is exceptional at $U(9,H)=U(19,g)$.
The two uniform-composition comparisons in the source enlarge this budget to $U(70,g)$.
For every other exponent the coefficient is zero.
The zero-coefficient lemma applies at $U(70,g)$ because the growth inequality $g+65536\le U(70,g)$ supplies its positivity.
Combining the degree estimate and both coefficient cases proves $\mathcal B_{U(70,g)}(P_c)$.
Take $P'=P_c$.
Its support may shrink, which is allowed; no equality of coefficient vectors or of supports is asserted.
If $P=0$, the support index set is empty and the same construction returns the empty sum, hence the zero polynomial.
The source does not need a nonzero hypothesis on $P$ for this conclusion.
See [reading the coefficient replacement clause](../Edition/P/AdditionalResults/B/BoundedLinearRelationsAndEvaluations.lean#L65-L95).
In [P.M69090 43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69090.lean#L43-L43), w137093 assembles these two results by applying w082931 to w409865 and w842139, the already proved fibre-ideal/subspace and equivalence-extension inputs.

### Choosing bounded primitive elements in the two field models

The primitive-sum step above uses [P.M19827 72–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L72-L118), original `v418731`. For a finite family $(c_l)_{l\in I}$ integral over a characteristic-zero field $k$, suppose each minimal polynomial has degree at most $g$. The proof constructs nonnegative integer coefficients $n_l\le g^{|I|}$ such that every $c_l$ lies in the field generated over $k$ by $\sum_l n_lc_l$.

Embed the ambient field into an algebraic closure $A$ by $\phi$. In $A^I$ form the finite set $S$ of tuples of roots of the respective minimal polynomials, deleting the tuple $\phi(c)$ itself. Each root set has at most $g$ elements, so $|S|\le g^{|I|}$. For every $\rho\in S$ the linear polynomial
$$
L_\rho(X)=\sum_l(\phi(c_l)-\rho_l)X_l
$$
is nonzero: some coordinate differs from $\phi(c_l)$. The proof chooses the coefficients simultaneously outside the zero sets of all these polynomials. If every tuple in the grid $\{0,\ldots,g^{|I|}\}^I$ were a zero of at least one $L_\rho$, their product would vanish on the grid. Its degree in each variable is at most its total degree $|S|$, which is strictly less than the grid size in that variable. The grid lemma would give a zero polynomial. Since $A$ is a field, some factor would be zero; evaluation at each coordinate unit vector would then give $\rho_l=\phi(c_l)$ for every $l$, contrary to the deletion of $\phi(c)$.

Fix a tuple of integers outside these zero sets. Let $M=k(c_l:l\in I)$ and $a=\sum_l n_lc_l$. The extension $M/k$ is finite because the family is finite and algebraic. Any $k$-embedding of $M$ into $A$ agreeing with $\phi$ on $a$ gives a tuple of roots of the original minimal polynomials. If this tuple differed from $\phi(c)$, the chosen coefficient tuple would separate the two images of $a$. It therefore agrees on every generator, hence agrees on $M$. By the characteristic-zero primitive-element criterion used in the source, this implies $M=k(a)$. The final inclusions in lines 113–118 transport this generation statement back along the inclusion of $M$ in the original ambient field.

In [P.M19827 328–338](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L328-L338), the base field for this argument is instead $\overline{\mathbb Q}(z)$. Assume $z$ is algebraically independent and $|z|+1\le g$. A bounded algebraic presentation of size $g$ for each $w_l$ then yields a nonzero relation of total degree at most $g+2$ with $z$, hence an algebraic element with minimal polynomial degree at most $g+2$ over this base. The primitive-element lemma gives weights at most $(g+2)^{|I|}$. The condition
$$
(g+2)^{|I|}+2|I|+g+1\le G
$$
allows these integers to be used as bounded coefficients in the sum-evaluation lemma at size $G$. Each summand is the monomial of degree one in its corresponding coordinate with the chosen integer coefficient; the coefficient bound follows strictly from the displayed budget. Applying the sum-evaluation lemma (P.M19827 322–327) yields a bounded algebraic presentation at $U(2,G)$ for the chosen primitive element. The inclusion of every original $w_l$ in $\overline{\mathbb Q}(z,a)$ is transported from the primitive-element theorem by the inclusion of the base field and of the chosen sum.

This explains the separate uses of the primitive-element lemma in `pre`: it is applied to the actual coefficient family in $F$ and to the joint tuple $(e,\rho)$ in $R$. The natural-integer weights ensure size control in the presentation predicate. The later relative-generator lemma in P.M86469 51–74 only needs a primitive element in a $k$-linear span and does not impose these same integer-weight bounds. See [reading `exists_scalar_mul_integral_poly`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L77-L123).

### Why a separating polynomial bounds the size of a coefficient

The preparatory field model uses a stronger statement than algebraicity of its coefficients over the parameter field. In [P.M19827 287–319](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L287-L319), the size predicate $S_g(z,a)$ requires a nonzero integer polynomial of bounded size vanishing at the option-indexed tuple $(a,z)$, together with $|z|\le g$. The integer coefficients are part of this predicate; a relation over an arbitrary coefficient field with small degree alone is not sufficient.

When $|z|+1\le g$, `w176594` converts a witness for $S_g(z,a)$ to a nonzero polynomial over $\overline{\mathbb Q}$ with `productCoeff` bound $g+2$, still vanishing at $(a,z)$. The integer-to-algebraic-number coefficient map is injective. The bounded polynomial input gives the new coefficient bound and the evaluation identity ensures the relation is unchanged.
For the separating-polynomial lemma `w215399`, write $k_0=\overline{\mathbb Q}$ and assume $|z|+|\eta|+1\le g$, $S_g(z,\eta_i)$ for every $i$, and a size-$g$ polynomial $P$ over $k_0$ with
$$
P(c,\eta)=0,\qquad P(c',\eta)\ne0.
$$
The second condition shows that the specialized univariate polynomial $P(T,\eta)$ is nonzero. The conclusion is $S_{U(10,g+2)}(z,c)$.

Put $g'=g+2$. To obtain the integer relation, line 294 starts from a nonzero relation over $k_0$ of size at most $U(9,g')$. Converting it to an integer polynomial costs one more application of the growth bound, giving $U(1,U(9,g'))=U(10,g')$. Why does the input need nine applications? This is the hypothesis of the extension step in `P.M89610 36–37`.

Suppose no nonzero relation over $k_0$ of size at most $U(9,g')$ vanishes at $(c,z)$. In an algebraically closed extension $E$ choose an algebraically independent tuple $y$ indexed by the same option type as $(c,z)$. The proof takes an algebraic closure of the fraction field of a polynomial ring and uses its variables. The two tuples agree on vanishing for every polynomial of size at most $U(9,g')$. Only the zero polynomial within that bound can vanish at either tuple.
Apply the equivalence-extension input to this agreement, adjoining the extra tuple $(c',\eta)$ on the first side. The variable-count inequality follows from $|z|+|\eta|+1\le g$, with one further coordinate for $c'$. This produces $w$ in $E$ indexed by the same option type as $(c',\eta)$ and agreement at the smaller bound $g'$ for the joint tuples
$$
((c,z),(c',\eta))\quad\text{and}\quad(y,w).
$$
The local lemma in lines 302–308 obtains the corresponding bounded vanishing equivalence on every injectively reindexed subtuple. It uses the polynomial bound for renaming along an injection, rather than an assumption that all full evaluation kernels are equal.

Apply this equivalence first to the coordinates occupied by $c,\eta$, and then to those occupied by $c',\eta$. It transfers both the vanishing and the nonvanishing:
$$
P(y_{\mathrm{none}},w_{\mathrm{some}})=0,\qquad
P(w_{\mathrm{none}},w_{\mathrm{some}})\ne0.
$$
By the specialization lemma [P.M19827 40–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L40-L46), the first distinguished coordinate $y_{\mathrm{none}}$ is algebraic over $k_0(w_{\mathrm{some}})$. That lemma views the multivariate polynomial as univariate in the distinguished coordinate, evaluates the other coefficients, and uses the nonvanishing at the alternative value to establish a nonzero polynomial after specialization.

For each $\eta_i$, the conversion from its integer presentation gives a size-$(g+2)$ nonzero polynomial $Q_i$ over $k_0$ vanishing at $(\eta_i,z)$. Reindex the joint tuples again to transfer $Q_i$ to $(w_{\mathrm{some}(i)},y_{\mathrm{some}})$. The polynomial itself remains nonzero; independence of $y_{\mathrm{some}}$ ensures its specialization in the distinguished coordinate is nonzero. Thus each $w_{\mathrm{some}(i)}$ is algebraic over $k_0(y_{\mathrm{some}})$.
Every element of the field generated by these $w_{\mathrm{some}(i)}$ over $k_0$ is algebraic over $k_0(y_{\mathrm{some}})$, as follows by field-generation induction. Transitivity of algebraicity now makes $y_{\mathrm{none}}$ algebraic over $k_0(y_{\mathrm{some}})$, contradicting the independence of the whole tuple $y$. This is the contradiction in lines 316–319. It gives the required bounded relation without bounding the alternative value $c'$.
See [reading `size_at_most_of_separating_polynomial`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L297-L324).

**Evaluating a polynomial with bounded coefficients.** The sum-evaluation lemma [P.M19827 322–327](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L322-L327) requires that the number of variables plus the number of summands plus $|z|+2$ be at most $G$. The bounded polynomial input then sums the size-$G$ polynomials with resulting bound $U(1,G)$. The coordinate sizes can also be increased to this budget. The quotient/evaluation closure input then gives size $U(2,G)$ for the evaluation of the sum. Independence of the reference basis $z$ is required in that input.

In `w824522` (lines 339–349) let $a$ be a polynomial over $F$ and $\xi$ its evaluation tuple in the extension. The proof represents its evaluation using separate variables for every coefficient indexed by $\operatorname{supp}(a)$ and for every coordinate of $\xi$. In particular the new polynomials have the forms
$$
A_m(C,X)=C_m X^m,\qquad m\in\operatorname{supp}(a).
$$
They have degree at most $1+\deg a$ and coefficients zero or one. Their evaluations at the combined tuple sum to $a(\xi)$, with the coefficients embedded from $F$. The sum-evaluation lemma applies to the combined variable count and the summand count under the exact sufficient inequality
$$
2|\operatorname{supp}(a)|+|\nu|+|\tau|+\deg a+2\le G,
$$
where $\nu$ indexes $\xi$ and $\tau$ indexes $z$. This explains why the support cardinality occurs twice: once in the new variables and once in the finite family of summands. The conclusion is $S_{U(2,G)}(z,a(\xi))$.
For division (lines 350–352), the same quotient closure input at size $G$ is applied directly to the pair $(a,b)$ and the two coordinate polynomials, with the explicit hypothesis $b\ne0$ and the variable-count bound $|\tau|+2\le G$. It gives $S_{U(1,G)}(z,a/b)$, not $S_G(z,a/b)$. In the preparatory theorem the polynomial evaluations have already acquired size $U(2,G)$, so the division raises that budget to $U(3,G)$. Compare [reading evaluation and division lemmas](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L327-L357).

### The bounded relation-transfer lemmas for parameter fibres

The transfer in P.M29087 uses three separate conclusions of P.M86320:
the target fibre has a prime vanishing ideal, the ratio independence
and relation survive the transfer, and the new coefficient tuple
can be chosen with the required full kernel inclusion. In the following
write $k_0=\overline{\mathbb Q}$ and $I(t)=\ker(\operatorname{ev}_t)$
for evaluation over $k_0$. Write $z\sim_b z'$ for agreement on the
vanishing of all polynomials satisfying the size predicate at $b$.
This bounded agreement is not equality of full kernels.

**Polynomial arrays and their evaluations.**
In [P.M86320 16–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L16-L54), for a finite set $M$ of
finitely supported exponent vectors, the source defines
$$
[M;e](X)=\sum_{m\in M}e_m X^m.
$$
If the support of $A$ is contained in $M$, taking $e_m=A_m$
recovers $A$: the extra summands have zero coefficients.
Mapping coefficients commutes with this sum of monomials
(`w524719`), and the corresponding evaluation identity
`w134021` allows the coefficient array to be viewed in
the field containing the evaluation tuple.
The support of the sum is contained in $M$, hence a bound
on the exponents at one coordinate bounds its individual
variable degree (`w686402`).
Evaluation of the coefficient variables in the polynomial
array with formal coefficients $X_m$ specializes it to
the array with coefficients $e_m$ (`w578193`).
An injective field map preserves an evaluation kernel exactly,
by commutation with evaluation and reflection of zero
(`w879837`).

If every $m\in M$ has total exponent at most $B$,
map $m$ to the function $j\mapsto m_j$ into $\operatorname{Fin}(B+1)$.
Every exponent has the required bound and the map is injective
by extensionality of finitely supported functions.
Consequently $|M|\le(B+1)^{|\nu|}$ for the variable index set $\nu$.
The lemma `box` uses the union of the supports of an entire
finite polynomial family as $M$, not a separate full exponent box
for each polynomial. Each member of $M$ actually occurs in some
support. This latter property is used to bound the distinguished
exponent of the relation in P.M29087 115–116.

**Vanishing of rational expressions on the nonzero-denominator locus.**
In [P.M86320 56–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L56-L85), take numerators $a_i$,
one denominator $b$, and a polynomial $P$ on the ratio indices.
Polynomial induction gives $n$ and a polynomial $Q$ in the
original variables, chosen independently of the extension field
and evaluation tuple $\xi$, such that for $b(\xi)\ne0$,
$$
Q(\xi)=b(\xi)^n P\big((a_i(\xi)/b(\xi))_i\big).
$$
For constants the pair is $(0,P)$, with the constant interpreted
in the original variable ring.
For addition the pairs $(n,Q),(n',Q')$ give
$(n+n',Qb^{n'}+Q'b^n)$.
For multiplication by the ratio variable $X_i$ the new pair
is $(n+1,Qa_i)$.
The evaluation identity follows from multiplication and cancellation
in the field under the nonvanishing hypothesis.

Assume $\xi$ realizes the full vanishing ideal of a set $X$
and $b(\xi)\ne0$.
Apply the generic-point test to $bQ$, rather than just $Q$.
At $\xi$, the factor $b(\xi)^{n+1}$ is nonzero, so
$(bQ)(\xi)=0$ is equivalent to vanishing of the original ratio
polynomial. At a point $x\in X$ with $b(x)=0$, the extra factor
makes $(bQ)(x)=0$ automatically. At every other point cancel
the nonzero power of $b(x)$.
Thus `v343061` identifies vanishing of the ratio polynomial at
the generic tuple with vanishing at every $x\in X$ with $b(x)\ne0$.
The proof does not require the denominator to be nonzero
everywhere on $X$.

**Realizing a prime kernel with a common fraction field.**
The lemma `v424036` in [P.M86320 87–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L87-L106)
starts with a prime ideal $\mathfrak p$ of $K[X_\nu]$.
The field $E$ is the fraction field of the domain
$K[X_\nu]/\mathfrak p$.
The tuple $\zeta$ consists of the images of the variable classes.
Equality of algebra homomorphisms on variables shows that
evaluation at $\zeta$ is the composite of the quotient map
and the domain's inclusion into its fraction field.
The inclusion is injective, so $I_K(\zeta)=\mathfrak p$.
If the coefficient field and the variable index set are countable,
the polynomial ring is countable, its quotient is countable,
and the localization cardinality bound gives countability of $E$.
For any tuple $x$ in a field $F/K$ with exactly this kernel,
evaluation factors through an injective homomorphism
$K[X_\nu]/\mathfrak p\to F$ and extends to its fraction field.
The resulting map sends $P(\zeta)$ to $P(x)$ for every $P$.
The equality of kernels, not just one inclusion, is what
permits this extension to a field embedding.

**Encoding variable coefficients as bounded tests.**
For a polynomial on parameter and point variables, partial
evaluation $\operatorname{ev}_z P$ replaces parameter variables
by their values and leaves the point variables as indeterminates.
In [P.M86320 110–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L110-L127), equality of the
two algebra maps on both variable blocks gives
$$
(\operatorname{ev}_z P)(x)=P(z,x).
$$
In a monomial, substitution of a constant contributes degree zero
and substitution of a variable contributes degree at most one.
The degree estimate for the sum of the substituted monomials
therefore gives $\deg\operatorname{ev}_z P\le\deg P$.

The next construction, [P.M86320 129–149](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L129-L149),
takes maps $i:M\to\tau$ and $j:\nu\to\tau$ and forms
a polynomial over $k_0$ in the combined tuple variables:
$$
G_{i,j}(Z)=\sum_{m\in M}Z_{i(m)}\prod_{l\in\operatorname{supp}(m)}Z_{j(l)}^{m_l}.
$$
Evaluation at $z$ equals the polynomial array with coefficients
$z_{i(m)}$, evaluated at the coordinates $z_{j(l)}$.
The exponent of each encoded monomial is
$\operatorname{single}(i(m),1)+m.\operatorname{mapDomain}(j)$.
Even if $j$ identifies indices, the total exponent of the
second term equals the total exponent of $m$, by the sum formula
for `mapDomain`. Hence the total degree of each encoded monomial
is at most $g$ if $|m|<g$.
Its coefficient is $1$, satisfying the bounded-coefficient predicate.
If $|\tau|+|M|+2\le g$, the polynomial-closure sum bound gives
size $U(1,g)$ for $G_{i,j}$ (`w675137`).
No independent-variable assumption on the chosen coordinate
maps is needed for this evaluation identity.

In [P.M86320 151–179](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L151-L179), assume
$z\sim_{U(3,g)}z'$.
The renaming closure bound transfers a size-$g$ equation
on two selected coordinate blocks: rename it along the
map assembling those blocks, then apply the bounded test.
This is `w568198` and requires the sum of the original
and combined index counts to be at most $g$.
The encoded array identity transfers its vanishing and nonvanishing
(`w801325`).
For the ratio equations, the source transfers an equality of
the form
$$
[M;z\circ i](z\circ j)\,z_l=[M;z\circ i'](z\circ j).
$$
It applies product closure to $G_{i,j}Z_l$ and to
$-G_{i',j}$, then sum closure to the difference.
The two products have size $U(1,U(1,g))$ after enlarging
the smaller inputs; the sum is bounded by $U(3,g)$
using the growth composition inequalities.
This gives `w678029`. In particular quotient identities are
transferred by equations after clearing the denominator, rather
than treating division as an operation on bounded polynomials.

**Transporting the zero partial polynomial.**
In [P.M86320 187–190](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L187-L190), suppose
$z\sim_{U(9,g)}z'$ and $\operatorname{ev}_{z'} P=0$
for a size-$g$ polynomial $P$.
For every point tuple $v$ over the algebraically closed field,
the equivalence-extension input gives a tuple $v'$ with
$(z,v)\sim_g(z',v')$, provided the coordinate-count bound holds.
Since $\operatorname{ev}_{z'}P$ is the zero polynomial,
$P(z',v')=0$.
Transfer this equation back to obtain $P(z,v)=0$.
The polynomial evaluation extensionality theorem over the
algebraically closed field gives $\operatorname{ev}_z P=0$.
Thus the conclusion is a polynomial identity, not just
vanishing at one selected tuple.

**Primality of the target fibre's vanishing ideal.**
In [P.M86320 195–248](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L195-L248), let $X$ be the
fibre over $\kappa$ with generic tuple $\xi$, and put
$X'=\{x:A(\eta,x)=0\ \forall A\in T\}$.
Let $K$ be an uncountable algebraically closed extension of $k_0$.
Assume $|\iota|+|\nu|\le s$, that every equation in $T$ has
size at most $s$, and that $\kappa\sim_{U(9,U(9,U(3,g)))}\eta$.
Write $J=I_K(X')$ for its vanishing ideal over $K$.
The supplied fibre-ideal bound applies to the set of joint
parameter/point tuples satisfying the equations of $T$,
because that set is invariant under size-$s$ agreement.
It gives at most $U(9,s)$ minimal primes of $J$ and generators
of degree at most $U(9,s)$ for each of those primes.
Assume for a contradiction that $J$ is not prime.
For each minimal prime $\mathfrak q$ choose
$f_{\mathfrak q}\in\mathfrak q$ with degree at most $U(9,s)$
and a point $x_{\mathfrak q}\in X'$ at which $f_{\mathfrak q}$
does not vanish.
Such a choice is forced by the bounded-generator conclusion:
if every bounded generator of $\mathfrak q$ vanished on $X'$,
then $\mathfrak q\subseteq J$, and since $J\subseteq\mathfrak q$
the equality would make $J$ prime.

Use the common monomial support $M$ of the $f_{\mathfrak q}$,
with coefficient arrays $e_{\mathfrak q}$.
The bound on the number of monomials gives
$$
|M|\le (U(9,s)+1)^s.
$$
The joint block of all coefficient arrays and all point witnesses
has index set $\operatorname{MinPrimes}(J)\times(M\sqcup\nu)$
and size at most $U(9,s)((U(9,s)+1)^s+s)$.
This is the block to be extended, rather than a single point
or a single polynomial.
The bound on $g$ in line 196 ensures that the entire block fits.
Together with the assumed agreement of the parameters, it allows
equivalence extension from $\eta$ to $\kappa$ with this whole block.
Denote the resulting arrays by $\widetilde e_{\mathfrak q}$
and points by $\widetilde x_{\mathfrak q}$.
The transferred agreement is at $U(9,U(3,g))$,
which in particular supplies the size $U(3,g)$ tests.

By the renamed-equation test, each $\widetilde x_{\mathfrak q}$
is a point of $X$.
Put $\widetilde f_{\mathfrak q}=[M;\widetilde e_{\mathfrak q}]$.
The encoded-array test transfers
$f_{\mathfrak q}(x_{\mathfrak q})\ne0$ to
$\widetilde f_{\mathfrak q}(\widetilde x_{\mathfrak q})\ne0$.
Therefore $\widetilde f_{\mathfrak q}(\xi)\ne0$ by the
generic-point property of $\xi$.
The product of these values in the field is nonzero,
so the same generic-point property supplies one point $v\in X$
at which all $\widetilde f_{\mathfrak q}$ are nonzero.
It is important that this common point is chosen after
transferring every polynomial and its witness.

Apply equivalence extension a second time, in the opposite
direction, from the enlarged tuple at $\kappa$ to the enlarged
tuple at $\eta$, now adjoining $v$.
The resulting point $v'$ is in $X'$ by the equation test.
The product $\prod_{\mathfrak q} f_{\mathfrak q}$ lies in every
minimal prime of $J$ and hence in its radical.
Some power of that product belongs to $J$; it vanishes at $v'$.
Since the evaluation field has no nonzero nilpotents,
the product itself vanishes, so one factor does.
The encoded-array test transfers this vanishing back to
$\widetilde f_{\mathfrak q}(v)=0$.
This contradicts the common nonvanishing at $v$.
The proof also handles an empty minimal-prime family:
the product is then $1$, and the asserted radical vanishing
at $v'$ is already impossible.
This establishes `w403806`, with the larger budget needed for
two successive witness extensions.

**Transferring independence of the selected ratios.**
In [P.M86320 250–294](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L250-L294), take the two
parameter/coefficient tuples $z,z'$ and generic tuples $\xi,\xi'$
for their fibres. The maps $e,i,i'$ select respectively
the defining-equation parameters, the numerator/denominator
coefficient arrays on $M$, and the relation coefficients on $M'$.
Each defining equation has size at most $g$, and each exponent
in $M$ or $M'$ has total degree strictly less than $g$.
The count $3(|\tau|+|\iota|+|\nu|+|\delta|+|M|+|M'|)+9\le g$
allows the proof to combine these arrays in the polynomial tests.
Write $A_o=[M;z\circ i(o)]$ and $A'_o=[M;z'\circ i(o)]$.
Let $b=A_{\mathrm{none}}$, $b'=A'_{\mathrm{none}}$.
The hypothesis is $b(\xi)\ne0$ together with independence
of the ratios indexed by the second `some` block, and
vanishing of the relation on the full option-indexed ratio tuple.
The joint tuples agree at $U(9,U(9,U(3,g)))$.

First $b'(\xi')\ne0$. Otherwise $b'$ vanishes on all of $X'$.
For every $y\in X$, extend the parameter agreement by $y$
to obtain $x\in X'$ with the smaller bounded agreement.
The membership follows from the defining-equation test,
and the encoded-array test gives $b(y)=0$.
The generic-point test would imply $b(\xi)=0$,
contrary to the hypothesis.

Suppose now that a nonzero polynomial $P'$ over $K$ vanishes
on the selected ratios at $\xi'$.
There is no size restriction on $P'$.
Consider the finite family $\mathcal H$ of all polynomials
on the parameter/coefficient block and a new ratio block
satisfying the size predicate at $U(9,U(3,g))$
whose partial evaluation at $z'$ is not the zero polynomial.
The finiteness is the supplied bounded-polynomial count,
used with empty auxiliary index set.
Over $K$, the product
$$
P'\prod_{H\in\mathcal H}\operatorname{ev}_{z'}H
$$
is a nonzero polynomial. Polynomial evaluation extensionality
therefore supplies a tuple $u$ at which the product is nonzero.
In particular $P'(u)\ne0$ and all the indicated partial
polynomials are nonzero at $u$.
The choice is made using the arbitrary $P'$ as one extra
factor, not by assuming that $P'$ is one of the bounded tests.

Let $r$ be the selected independent ratio tuple at $\xi$.
The source establishes agreement at $U(9,U(3,g))$ between
$(z,r)$ in the field containing $\xi$ and $(z',u)$ in $K$.
For a bounded joint polynomial $H$, vanishing at $(z,r)$
implies that $\operatorname{ev}_z H=0$, by independence over $K$.
The zero-partial-polynomial lemma gives
$\operatorname{ev}_{z'}H=0$, hence $H(z',u)=0$.
Conversely, if $H(z',u)=0$, the choice of $u$ forces
$\operatorname{ev}_{z'}H=0$. The same lemma in reverse
gives $\operatorname{ev}_z H=0$, and evaluation at $r$ gives zero.
This proves both directions of agreement, including tests
that have identically zero partial evaluation.

Use equivalence extension at input size $U(3,g)$ on these
two enlarged tuples, adjoining the original generic point $\xi$.
It gives a point $x$ over $K$ on the new side with the
required smaller agreement.
Renamed defining equations show $x\in X'$.
The array nonvanishing test ensures $b'(x)\ne0$.
For each selected ratio the original identity
$b(\xi)r_i=A_{\mathrm{some}(\mathrm{some}(i))}(\xi)$
transfers by the multiplication-equation test to
$$
b'(x)u_i=A'_{\mathrm{some}(\mathrm{some}(i))}(x).
$$
Cancel the nonzero denominator.
The generic ratio vanishing lemma applied to $P'$ and $\xi'$
now gives $P'(u)=0$, contradicting its selection.
Therefore the new selected ratios are algebraically independent.
This argument rules out relations of arbitrary degree, using
only bounded tests and the additional witness extension.

**Transferring the specified relation.**
For the second conclusion, [P.M86320 295–305](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L295-L305),
fix any $x\in X'$ at which $b'(x)\ne0$.
Extend the bounded agreement from $z'$ to $z$ with both
$x$ and its full option-indexed tuple of ratios.
The corresponding point $y$ is in $X$ by the defining equations,
and $b(y)\ne0$ by the encoded-array test.
The accompanying ratio block at $y$ equals the true ratios there,
by the transferred multiplication equations and cancellation.
The original relation vanishes on this tuple by the generic
ratio vanishing lemma for $X$.
Encode the relation using the coefficient array on $M'$.
Its vanishing transfers to the full ratio tuple at $x$.
This holds for every $x\in X'$ with nonzero denominator,
so the generic ratio vanishing lemma for $X'$ gives the
specified transferred relation at $\xi'$.
Together these are the two conclusions of `v159054`.

**Choosing coefficient tuples with full kernel inclusion.**
The remaining lemma `w700363` in
[P.M86320 308–343](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86320.lean#L308-L343) begins with a coefficient
tuple $c$ at $\kappa$, a bounded-defect tuple $\eta$ at $G$,
and the framework condition for $\kappa$ relative to $I(\eta)$ at $U(35,U(20,G))$.
Here $2|\iota|+|\pi|+2\le G$, where $\pi$ indexes $c$.
The set of joint tuples equivalent to $(\kappa,c)$ at $G$
is invariant at $G$, by transitivity of bounded agreement.
The supplied prime-selection input at $G$ therefore gives
a prime $\mathfrak p\subseteq I(\kappa,c)$ with bounded
generators at $U(20,G)$, and ensures that tuples satisfying
the framework condition at $G$ relative to $\mathfrak p$
belong to that equivalence class.

Realize $\mathfrak p$ as $I(\zeta)$ in a countable fraction
field $E$ by `v424036`.
Write $\zeta_0=\zeta\circ\operatorname{inl}$ for the parameter
block. The source proves the exact equality
$$
I(\zeta_0)=I(\eta).
$$
For the forward inclusion, the tuple-and-ideal closure input
at $U(20,G)$ applies to $\zeta$ and its coordinate projection.
The projection coordinates are bounded rational expressions
in $\zeta$ (the corresponding coordinate variables suffice).
It gives bounded generators of $I(\zeta_0)$ at $U(35,U(20,G))$.
Each of these vanishes at $\kappa$: rename it to the parameter
block of $\zeta$, use $\mathfrak p\subseteq I(\kappa,c)$,
and evaluate. The framework condition at $\kappa$ transfers
these bounded generators into $I(\eta)$.
Thus the entire ideal $I(\zeta_0)$ is contained in $I(\eta)$.

For the reverse inclusion, use the bounded generators at $G$
of $I(\eta)$ itself.
The full kernel inclusion in the framework condition gives
vanishing of each such generator at $\kappa$.
Embed $E$ in $K$ over $k_0$ by the given embedding input;
the embedded $\zeta$ has kernel exactly $\mathfrak p$.
The prime-selection conclusion gives size-$G$ agreement
of this embedded tuple with $(\kappa,c)$.
Injective renaming of the generator into the joint variables
preserves its size bound. Its vanishing at $(\kappa,c)$
therefore transfers to the embedded $\zeta$, hence to $\zeta$.
This proves inclusion of the bounded generators, and thus
$I(\eta)\subseteq I(\zeta_0)$.

Realize this common prime kernel in its own countable fraction
field $k$. The universal maps of `v424036` give embeddings
$k\to E$ and $k\to K$ sending every polynomial evaluation of
its generic tuple to the corresponding evaluation at
$\zeta_0$ and $\eta$.
Use these embeddings as the $k$-algebra structures.
The embedding input now supplies $\psi:E\to K$ **over $k$**.
For every parameter polynomial $P$, compatibility with these
structures gives $\psi(P(\zeta_0))=P(\eta)$.
Taking $P$ constant shows compatibility over $k_0$;
taking $P=X_i$ shows $\psi(\zeta_{0,i})=\eta_i$.
Consequently the image of the entire tuple is $(\eta,c')$,
where $c'$ is the image of the other block of $\zeta$.
Its full kernel is $\mathfrak p$, by injectivity.
The prime-selection conclusion yields
$(\kappa,c)\sim_G(\eta,c')$, and the choice of $\mathfrak p$
gives $I(\eta,c')\subseteq I(\kappa,c)$.
This is stronger than choosing any tuple satisfying the
bounded agreement. In P.M29087 the inclusion is restricted
to the relation-coefficient block before applying general-type
specialization.

See the [reading array and fraction-field lemmas](../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L22-L141),
[encoded tests](../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L149-L196),
[primality and ratio transfer](../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L201-L311),
and [compatible coefficient realization](../Edition/P/UniformPoints/B/BoundedPolynomialRelationTransfer.lean#L314-L349).

### Transferring dominance between parameter fibres

The result in [P.M29087 205–221](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L205-L221), original `w087040`, reading `uniform_dominance_transfer`, takes a bounded family of equations $T$ and two parameter tuples $\kappa,\eta$ in an algebraically closed uncountable field $K$ over $\overline{\mathbb Q}$. For the parameter index set $\iota$ and ambient dimension $N$, assume $|\iota|+N\le s$ and that every $A\in T$ satisfies `productCoeff s` (P.M16746 24–25). Write $X_\lambda$ for the fibre at $\lambda$. The tuple $\eta$ satisfies the bounded-defect predicate and $\kappa$ satisfies the framework conditions relative to $I(\eta)$ at the prescribed larger budget. The conclusion is that a dominance witness for $X_\kappa$ implies a dominance witness for $X_\eta$. The fibres may differ, and the index of the new witness may change.

In [P.M29087 80–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L80-L125), the lemma `first` replaces the ambient field of the generic tuple by its generated field and embeds the given general-type ratio field $W$ there. It obtains $d\le N$ with $d>0$, and generators $w$ indexed by $\operatorname{Option}(\operatorname{Fin}d)$, with the coordinates indexed by `some` algebraically independent. The generator presentation gives a common nonzero denominator and numerators in the generic coordinates. The minimal-relation input supplies a nonzero polynomial $R$ generating the evaluation kernel of the embedded tuple, of total degree at most $(N+1)(c+2)^N$. The degree in the distinguished variable is the last-generator minimal polynomial degree of that embedded tuple. The monomial arrays $M,M'$ for the ratios and $R$ have total degrees at most $B$. The proof retains the additional bound on the distinguished exponents in $M'$ relative to the original tuple $w$, using the minimal polynomial degree comparison under the embedding. These bounds also control the subsequent transfer.

In [P.M29087 158–203](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L158-L203) (`mid`), the proof shows that the target fibre has prime vanishing ideal. Each monomial array has cardinality at most $m$ if $(B+1)^{s+1}\le m$. Thus the coefficient block (the numerator and denominator coefficients together with the coefficients of $R$) has cardinality at most $(s+2)m+m$. Write $a$ for this entire original coefficient tuple. The comparison lemma `w700363` produces a new tuple $a'$ such that $(\kappa,a)$ and $(\eta,a')$ agree on the bounded polynomial conditions required by the relation-transfer lemma, and

$$
I(\eta,a')\subseteq I(\kappa,a).
$$

This is full ideal inclusion in addition to bounded agreement. Applying the polynomial relation-transfer lemma at a generic tuple of $X_\eta$ shows that the designated ratios remain algebraically independent and that the transferred tuple of ratios satisfies the transferred polynomial relation. Restricting the displayed ideal inclusion to the relation-coefficient block gives $I(r')\subseteq I(r)$, where $r,r'$ are the old and new coefficients of $R$.

The lemma [P.M29087 20–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L20-L51) (original `w745322`) uses this direction of inclusion. It forms the fields generated by each relation-coefficient tuple over $\overline{\mathbb Q}$, and the extensions generated by their corresponding tuples of field generators. The descent lemma supplies general type and the required degree comparison for the old presentation over its coefficient field. The already proved specialization theorem then transfers general type to the new presentation over its coefficient field, and the base-change lemma transfers it to the new extension over $K$. Finally P.M29087 127–155 (original `v761359`) turns the new ratios into a dominance witness. Repeating numerator indices via a surjection preserves the generated field, and a selected independent ratio is transcendental, ruling out the bottom intermediate field.

The budgets are explicit. In the order of definitions at P.M29087 53–56, put

$$
\begin{aligned}
c&=(s+2)^{2^{s+16}},\\
B&=U(9,s)+(s+1)(c+2)^s+c+s,\\
m&=(B+1)^{s+1},\\
p&=(B+9)(m+s),\qquad g=99(p+1).
\end{aligned}
$$

The inequalities at lines 73–78 and $N\le s$ verify the hypotheses of `mid` with these choices. The budget for the framework conditions is $U(35,U(20,U(9,U(9,U(3,g)))))$. The proof at lines 58–71 bounds this by $\operatorname{ackIterate}(7,100^3,s)$. The five nested $U$ applications are bounded by $U(76,g)$ and then by the indexed Ackermann estimate for $U$, applied to the already controlled $g$. This bound controls the parameter transfer. The index of the resulting dominance witness can vary. See the [reading proof](../Edition/P/UniformPoints/G/GeneralTypeDominanceTransfer.lean#L26-L227).

### How a bounded family of equations becomes a parameterized fibre

The separating-polynomial input for equations over $\Omega=\mathbb Q(t)$ is constructed in [P.M65767 18–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M65767.lean#L18-L63) (original `w856426`, reading `uniform_box_bound_of_inputs`). Its conclusion is the predicate `UniformBoxBoundFromDominance` in P.M16746 60–63. It assumes bounded-degree defining equations with coefficients in $\Omega$ and a dominance witness for $S$. The coefficient-field descent below removes this restriction for arbitrary coefficients in $k$.

First replace the possibly infinite family $T$ by a family $(g_i)_{i<n}$ chosen from $T$ with the same zero set. The finite-subset lemma gives $n\le(s+1)^N$, where $N\le s$ is the ambient dimension. For each $g_i$, the bounded monomial expansion uses indices $\alpha\in(\operatorname{Fin}(s+1))^{\operatorname{Fin}N}$, with coefficients $a_{i,\alpha}$ either zero or actual coefficients of $g_i$. Thus every $a_{i,\alpha}$ lies in $\Omega$. The coefficients may satisfy algebraic relations.

Replace these coefficients by independent *variables* in universal polynomials over $\overline{\mathbb Q}$, denoted `universalPolynomial N s i` in the reading edition. Their specialization at $(a_{i,\alpha})$ evaluates to $g_i$ in every ambient field used in the proof. In particular the fibre of the universal family at that tuple is exactly the original common zero set, after interpreting the equations in the ambient field. The proof uses this equality twice, first to transport dominance to the enlarged field and then to recover the hypersurface conclusion over $k$ (lines 41–46 and 52–63).

**Why dominance survives field extension.** The relevant lemma is [P.M73481 32–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L32-L60) (original `w910061`, reading `quarterMin`). For algebraically closed fields $k\subseteq K$ with $k$ of characteristic zero, let $X$ and $X_K$ be the common zero sets of the same family $(g_i)$ of polynomials over $k$, evaluated over $k$ and $K$ respectively. If $X$ satisfies the dominance condition at index $n$, the lemma proves the same condition for $X_K$ at index $n$.

Write $\xi$ for the original generic tuple and $E=k(\xi)$ for its coordinate field. The base-change input `BaseChangeProperties2` supplies a compatible extension $L'/K$ and a $k$-algebra embedding $j:E\to L'$. The image of every $k$-linearly independent family in $E$ is $K$-linearly independent. The proof uses finite generation of $E/k$ and the fact that its elements algebraic over $k$ already lie in $k$ (lines 34–36). The new tuple is $\xi'=j(\xi)$, interpreting each coordinate as an element of $E$. The two inputs to the lemma are stated in [P.M32657 70 and 84–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L70-L89). Earlier results in the proof supply both inputs.

The generic-point test for $\xi'$ must cover all polynomials over the larger field $K$. The auxiliary vanishing lemma ([P.M73481 17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L17-L19), original `w897614`) uses the Nullstellensatz. A polynomial vanishing on the common zero set over an algebraically closed field belongs to the radical of the ideal generated by the defining equations. It therefore vanishes on every extension-field solution, since some power evaluates to zero in a field. Applied over $K$, this gives the implication from vanishing throughout $X_K$ to vanishing at $\xi'$. This tuple solves all the defining equations by transport of evaluation along $j$.

For the converse (lines 47–55), fix $x\in X_K$. If a polynomial over $k$ vanishes at $\xi$, the original generic-point test and the vanishing lemma imply that it also vanishes at $x$. The linear-map factorization lemma ([P.M73481 12–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L12-L15), original `v236714`) thus gives a $k$-linear map $\varepsilon:E\to K$ satisfying $\varepsilon(Q(\xi))=Q(x)$ for every $Q$ over $k$. The factorization first passes through the quotient by the kernel of evaluation, identifies it with the image, and extends the linear map to the whole target space. Choose a $k$-basis $(e_\lambda)$ of $E$. The family $(j(e_\lambda))$ is $K$-linearly independent, so a second application of the factorization lemma gives a $K$-linear map $\ell:L'\to K$ with $\ell(j(e_\lambda))=\varepsilon(e_\lambda)$. Hence $\ell\circ j=\varepsilon$ as $k$-linear maps. Comparing the two $K$-linear maps on the monomial basis of $K[X_1,\ldots,X_N]$ yields

$$
\ell(P(\xi'))=P(x)\qquad(P\in K[X_1,\ldots,X_N]).
$$

In particular $P(\xi')=0$ implies $P(x)=0$ for every such $x$. The maps $\varepsilon$ and $\ell$ need only be linear.

The original numerator and denominator polynomials are extended coefficientwise to $K$. Their total degrees cannot increase (lines 37–46). If $r_i=a_i(\xi)/b(\xi)$ denotes an original ratio, the new ratio is $j(r_i)$. The new ratio field is $K(j(r_i):i<n)$. Were it the bottom intermediate field over $K$, every $j(r_i)$ would be in $K$. For any $r_i$ outside $k$, the pair $(1,r_i)$ is $k$-linearly independent, so $(1,j(r_i))$ must be $K$-linearly independent, a contradiction (lines 56–60). Thus the new ratio field is still nontrivial. The general-type condition is transported by [P.M73481 26–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L26-L31), original `v924429`. Restrict the codomain of the embedding of the original ratio field to the new ratio field, which is finitely generated over $K$ and generated by the images of the original generators, and apply `GeneralTypeStableUnderBaseChange`. These steps give every part of the dominance witness with the unchanged index $n$. See the [reading proof](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L17-L65).

To count the variables, put $q=(s+1)^s$ and

$$
b(s)=q^2+s^2+s+1.
$$

The coefficient-variable index set has cardinality $n(s+1)^N\le q^2$. Thus its cardinality plus $N+1$ is at most $b(s)$. The bounds on the degrees and integer coefficients of the universal polynomials give the required `productCoeff` predicate at $b(s)$. The first two auxiliary lemmas in the module (original `w428105` and `w411932`) control this budget and the composition of the framework's growth functions.

Embed $\overline{\mathbb Q}$ in $k$, using algebraic closedness and characteristic zero, and take the common extension $K$ supplied by the framework. The generic-point principle gives a parameter tuple $\eta$ with size parameter $m$; the proof enlarges the universal-equation budget to $m+b(s)$. The dominance-transfer input is applied first, and its output is passed to the fibre-power obstruction input. The latter supplies a polynomial $P$ in the parameter variables and $r$ copies of the $N$ point variables, where

$$
r\le C_2(m+b(s)),\qquad
C_2(u)\le\operatorname{ackIterate}(19,100^3,u).
$$

The polynomial $P$ is nonzero on at least one array in the fibre over $\eta$, and vanishes on rational arrays satisfying the specialized fibre equations and the prescribed parameter relations. It is not yet a polynomial in just the $N$ original point variables. This is exactly the type of the obstruction predicate in [P.M16746 57–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L57-L59).

Finally the source controls the total variable budget $n(s+1)^N+rN+1$ and the polynomial bound with `Control 19 (100 ^ 4) (m + budget s)`. It separately bounds $\operatorname{ackIterate}(19,100^3,m+b(s))$ by `Control 20 (100 ^ 1) s` using the bound on $m$ and the two auxiliary lemmas. The last line invokes `normalize_with_positions` (original `v537254`) with the original algebraic-independence hypothesis on $t$, membership of the actual coefficients in $\Omega$, the specialization data, and the nonvanishing and vanishing witnesses. Its output is transported along the fibre equality over $k$, yielding the desired bounded hypersurface. The proof of `normalize_with_positions` is in an earlier module.

See the [reading proof](../Edition/P/UniformPoints/U/UniformBoxGrowthAssembly.lean#L16-L68). The composition in [P.M93940 20–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L30) supplies the generic-point, dominance-transfer and fibre-power inputs before passing this bounded hypersurface result into the recursive cover.

### How the lattice model gives the obstruction on a fibre power

The assembly [P.M14100 14–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M14100.lean#L14-L100) (original `w877684`, reading `point_bound_of_tuples_and_lattice`) uses three principal inputs alongside seven background lemmas. The three inputs give a bounded array containing a nontrivial general-type subfield, bounded generators of such subfields, and the lattice-model polynomial. Its conclusion is `PolynomialObstructionOnFiberPower`, before the reduction from a fibre power to one point.

The growth functions $C_1,C_2,C_3$ supplied by these inputs are used at different stages. The proof of the budget lemma [P.M69660 184–198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L184-L198) (original `w375114`) chooses

$$
\begin{aligned}
g_0&=3(s+C_1(s)s)+C_1(s)+4,\\
g_2&=U(1,C_2(U(25,g_0))+U(25,g_0)),\\
g_4&=C_3(U(35,g_2))+U(35,g_2).
\end{aligned}
$$

The final bound is $U(71,g_4)\le\operatorname{ackIterate}(19,100^3,s)$. The indexed composition argument uses the given pointwise iteration bounds on the three functions without assuming monotonicity.

**A minimal prime for the combined array (lines 22–63).** The first input gives $n\le C_1(s)$, an array $\xi$ of $n$ rows in the fibre at $\eta$, and a nontrivial general-type subfield $W$ inside the field generated by $(\eta,\xi)$ over $\overline{\mathbb Q}$. Every polynomial over $\overline{\mathbb Q}$ vanishing at $(\eta,\xi)$ vanishes at every such array with the same parameter tuple. The ideal $I$ used by the source has two families of generators, the bounded polynomials in the parameter evaluation kernel $I(\eta)$, renamed into the combined variables, and the fibre equations, renamed separately into each row. Its variable count is at most $s+C_1(s)s$. Any tuple $(\kappa,x)$ with $I(\eta)\subseteq I(\kappa)$ and all rows in the fibre at $\kappa$ therefore annihilates $I$. The converse is not asserted for arbitrary $\kappa$.

The minimal-prime lemma P.M69660 40–49 applies using the common-field input, the bounded kernel condition on $\eta$, and the common vanishing relations of the array. It shows that the evaluation kernel of $(\eta,\xi)$ is a minimal prime over $I$. The proof then passes to a field $K_0$ generated by a tuple $z$ with exactly this evaluation kernel, carrying an embedding $i:W\to K_0$ and a nonconstant element from $W$. The field-extension lemma provides a further embedding $j:K_0\to L$ into an extension of $K$ with the required independence and generic-point properties. The minimal-prime bounds control the presentation of the evaluation kernel of $z$.

**Returning the subfield generators to the model (lines 64–92).** Apply the bounded-subfield input over $K$ at budget $U(25,g_0)$ to the subfield generated by the image of $W$ under $j\circ i$. The presentation of the fibre for this application uses the bounded relations of $z$, with an empty parameter index set. The source obtains polynomials $a_o$ over $K$ with a common denominator and coefficients satisfying the bounded-algebraic predicate over the empty tuple. The latter condition allows the coefficient lifting lemma of P.M69660 120–147 to replace them by bounded polynomials $b_o$ over $\overline{\mathbb Q}$. Reindex these polynomials to the variables of $z$. Their evaluations at $z$ map under $j$ to the evaluations of the $a_o$ in $L$.

In particular the denominator $b_{\mathrm{none}}(z)$ is nonzero. Define $w_l=b_{\mathrm{some}(l)}(z)/b_{\mathrm{none}}(z)$. The equality of generated fields in line 88 is an equality after adjoining the images in $L$ over $K$. The fields inside $K_0$ may differ. The descent lemma P.M69660 84–100 uses independence under $j$ and the nonconstant element from $W$ to deduce that the field generated by $w$ over $\overline{\mathbb Q}$ is of general type and is not the bottom field.

**The polynomial and the rational-specialization condition (lines 93–100).** Apply the lattice-model input at $U(35,g_2)$ to $w$. Its polynomial $Q$ has nonzero evaluation at $w$ and vanishes on the appropriate specializations whose coordinates lie in the exceptional field. P.M69660 148–182 (original `fin`) transfers this vanishing back to a polynomial $P$ on the combined parameters and point coordinates. Its hypotheses include the minimal prime over $I$, the bounded polynomial numerators and denominator, the nonzero denominator at $z$, the equations for the ratios $w_l$, and the coefficient-field condition for the exceptional field. Its conclusion gives the required nonvanishing at $z$ and vanishing on tuples in the exceptional field satisfying $I$. In particular, a rational tuple $(\kappa,x)$ with the stipulated parameter-kernel inclusion and all rows satisfying the fibre equations annihilates $I$ by the earlier ideal argument. Its coordinates belong to the exceptional field, so $P(\kappa,x)=0$. The original array $\xi$ is a nonvanishing witness since $z$ and $(\eta,\xi)$ have the same evaluation kernel. This is the obstruction supplied to the next stage, with the original number of rows and the bound on the polynomial retained.

See the [reading assembly](../Edition/P/UniformPoints/L/LatticeModelPointBoundAssembly.lean#L19-L105).

#### Why the array's evaluation ideal is a minimal prime

The minimality step in P.M14100 56–57 uses [P.M69660 20–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L20-L49), original `ext` and `w650654`. Write $I_k(v)$ for the kernel of polynomial evaluation over $k$ at $v$. The following argument is qualitative; bounded generation is applied only after minimality has been proved.

**Keep a nonvanishing witness while fixing the parameters.** Suppose $\eta'\in K^\sigma$ and $\eta\in F^\sigma$ satisfy $I_k(\eta')=I_k(\eta)$, where $F$ is algebraically closed, and the remaining index set $\tau$ is finite. Suppose $x'\in K^\tau$ and $A$ is a polynomial over $k$ with $A(\eta',x')\ne0$. The common-model theorem used at P.M69660 22 gives a field $K_0$ over $k$, a tuple $t$ in $K_0$, and embeddings $j:K_0\to K$ and $j':K_0\to F$ with $j(t)=\eta'$ and $j'(t)=\eta$. Both embeddings are needed so that parameter substitution can be performed once in $K_0$.
Define the algebra homomorphism
$$
T:k[X_\sigma,Y_\tau]\longrightarrow K_0[Y_\tau],
\qquad X_i\longmapsto t_i,\quad Y_l\longmapsto Y_l.
$$
For any embedding $i:K_0\to M$ over $k$ and tuple $y$ over $M$, the source verifies
$$
\operatorname{eval}_{i,y}(T(B))=B(i(t),y)
$$
by polynomial induction. The cases of a variable in the parameter block and in the point block use different substitutions.

Equip $K$ and $F$ with their $K_0$-algebra structures via $j$ and $j'$. The evaluation ideal $J=I_{K_0}(x')$ is prime, and $T(A)\notin J$ by the evaluation identity. Over the algebraically closed field $F$, the vanishing ideal over $K_0$ of the zero locus of $J$ is $J$, by the prime-ideal form of the Nullstellensatz used in line 35. Consequently there is an $x\in F^\tau$ in that zero locus with $T(A)(x)\ne0$. For each $B$ vanishing at $(\eta',x')$, the identity shows $T(B)\in J$, so $T(B)(x)=0$. Applying the same identity on the $F$ side yields
$$
I_k(\eta',x')\subseteq I_k(\eta,x),\qquad A(\eta,x)\ne0.
$$
In particular, this construction does not claim equality of the full joint ideals. It retains all the old relations and one specified nonrelation.

**Use the witness to rule out a smaller prime.** Assume that the parameter index $\sigma$ is also finite. Suppose $I\subseteq I_k(\eta,\xi)$, and every parameter relation $B\in I_k(\eta)$, renamed into the parameter block, belongs to $I$. Suppose also that every $x$ with $I\subseteq I_k(\eta,x)$ satisfies $I_k(\eta,\xi)\subseteq I_k(\eta,x)$. Let $\mathfrak q$ be a prime with
$$
I\subseteq\mathfrak q\subseteq I_k(\eta,\xi).
$$
The realization part of the common-field input produces an extension $E$ and a tuple $z=(\eta',x')$ in $E$ whose evaluation ideal is exactly $\mathfrak q$. The inclusion $\mathfrak q\subseteq I_k(\eta,\xi)$ implies $I_k(\eta')\subseteq I_k(\eta)$ after restricting to the parameter block. Conversely every relation in $I_k(\eta)$ becomes an element of $I$, hence of $\mathfrak q$, after renaming. This gives $I_k(\eta')=I_k(\eta)$.
If some $A\in I_k(\eta,\xi)$ did not belong to $\mathfrak q$, then $A(\eta',x')\ne0$. Apply the preceding witness-preserving construction to obtain $x$ over $F$ with
$$
I\subseteq\mathfrak q\subseteq I_k(\eta,x),
\qquad A(\eta,x)\ne0.
$$
The third hypothesis would imply $I_k(\eta,\xi)\subseteq I_k(\eta,x)$, contradicting $A\in I_k(\eta,\xi)$. Thus $\mathfrak q=I_k(\eta,\xi)$, which proves membership in the minimal-prime set. The argument uses equality only on the parameter block and uses a one-sided ideal inclusion on the joint tuple.
See [reading `ext` and `defect_ideal_mem_minimal_primes`](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L25-L54).

**Check all three hypotheses for the ideal of the array.** In P.M14100 39–57 set $\sigma=\iota\sqcup(\operatorname{Fin}(n)\times\operatorname{Fin}(N))$ and use the ideal $I$ of the preceding summary. For each row $i$, the map from $\iota\sqcup\operatorname{Fin}(N)$ to $\sigma$ acts by the identity on $\iota$ and sends $l$ to $(i,l)$ on the other block. Evaluation of the renamed equation is exactly evaluation of the original equation on that row; this is the identity in lines 46–49. The two kinds of generators of $I$ vanish on the array $(\eta,\xi)$, giving the first inclusion.
For the second inclusion let $J$ be the inverse image of $I$ under the renaming homomorphism from the parameter polynomial ring. Every bounded relation of $\eta$ at size $s$ belongs to $J$ by construction of $I$. Since $I_k(\eta)$ is generated by these bounded relations (the given bounded-tuple hypothesis), $I_k(\eta)\subseteq J$. This is what allows the minimal-prime lemma to use all parameter relations, even though the generators of $I$ contain only the bounded ones.
For the third condition, $I\subseteq I_k(\eta,x)$ implies that every row of $x$ solves the defining fibre equations, because the renamed equations are elements of $I$. The universal relation property of the chosen array then gives $I_k(\eta,\xi)\subseteq I_k(\eta,x)$. All the hypotheses of the qualitative minimal-prime argument now hold.
The size assertion for $I$ is a different step: the two renamings are injective, the original polynomials have size $s$, and the total number of variables is at most $s+C_1(s)s$. The budget $g_0$ in the assembly accommodates these counts. The bounded-minimal-prime input applied in line 63 now shows that the full ideal $I_k(\eta,\xi)$ is generated by its members of size $U(25,g_0)$. It is this bound that is used in the construction of the next model, not a bound on the number of equations initially chosen.

#### How polynomial vanishing over the enlarged coefficient field is transferred

Here $k$ is algebraically closed of characteristic zero, $K$ is a field over $k$, $F$ is an algebraically closed extension of $k$, and $j:K\to L$ is a $k$-embedding into a field over $F$ with compatible scalar maps. In [P.M69660 58–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L58-L80), the lemma `w910061` assumes that every $k$-linearly independent family in $K$ remains $F$-linearly independent after applying $j$. Given tuples $z\in K^\sigma$, $x\in F^\sigma$ with $I_k(z)\subseteq I_k(x)$, it proves
$$
P(j(z))=0\ \Longrightarrow\ P(x)=0\qquad(P\in F[X_\sigma]).
$$
The larger coefficient field in this implication is essential: the ideal inclusion alone only refers to polynomials over $k$.

**First extend a linear map over the small field.** Let $e_z:k[X_\sigma]\to K$ and $e_x:k[X_\sigma]\to F$ be the evaluation maps. The inclusion of kernels induces a $k$-linear map from the quotient by $\ker e_z$ to $F$. The quotient-to-range linear equivalence for $e_z$ identifies this with a map on $\operatorname{im}e_z$. Extend it to a $k$-linear map $\ell:K\to F$ using the vector-space extension theorem. Its defining property is
$$
\ell(e_z(Q))=e_x(Q)\qquad(Q\in k[X_\sigma]).
$$
This extension need not be multiplicative on $K$, and is not being used as a field specialization.

**Then extend over the larger field.** Choose a $k$-basis $(b_i)_{i\in J}$ of $K$. By the independence hypothesis, the linear-combination map $\lambda:F^{(J)}\to L$ with $\lambda(e_i)=j(b_i)$ is injective. The linear-map left-inverse theorem supplies an $F$-linear $r:L\to F^{(J)}$ with $r\lambda=\mathrm{id}$. Compose it with the linear-combination map on the values $\ell(b_i)$ to obtain
$$
\Lambda:L\longrightarrow F,\qquad
\Lambda=\bigl((c_i)\longmapsto\sum_i c_i\ell(b_i)\bigr)\circ r.
$$
Both sums represented by finitely supported coefficient families are finite, even if the basis is infinite. On each $b_i$ one has $\Lambda(j(b_i))=\ell(b_i)$ by the left-inverse identity; equality on the basis makes this true for every element of $K$.
For a monomial with exponent vector $\alpha$ and coefficient $c\in F$,
$$
(c X^\alpha)(j(z))=c\,j(z^\alpha).
$$
Apply $F$-linearity of $\Lambda$ and the defining property of $\ell$ on the monomial of coefficient one over $k$. This gives $c x^\alpha$. Additivity extends the identity to every polynomial over $F$, so $\Lambda(P(j(z)))=P(x)$. The claimed implication follows by evaluating at zero. See [reading linear evaluation transfer](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L63-L85).

**The converse with all specializations.** Assume that $K/k$ is finitely generated. In [P.M69660 103–114](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L103-L114), `up` first uses the existence clause of the base-change input to obtain $L,j$ and the boundary condition on $j$. Because $k$ is algebraically closed, every element of $K$ algebraic over $k$ belongs to the image of $k$ (P.M69660 18–19); thus the relative-algebraic-closure hypothesis of the independence clause of that input holds. The latter supplies precisely the linear independence used above.
It follows that $j$ preserves algebraic independence after changing scalars to $F$. Indeed if $z$ is independent over $k$, its evaluation ideal over $k$ is zero. For a polynomial $P$ over $F$ vanishing at $j(z)$, the linear evaluation transfer now gives $P(x)=0$ for every tuple $x$ over $F$. Since $F$ is infinite, polynomial extensionality gives $P=0$.
For a finite tuple $z$, the other conclusion of `up` is
$$
P(j(z))=0\iff
\forall x\in F^\sigma,\ I_k(z)\subseteq I_k(x)\ \Longrightarrow\ P(x)=0.
$$
The forward direction is the linear evaluation transfer. For the reverse, form the ideal $J$ generated in $F[X_\sigma]$ by the images of $I_k(z)$ under coefficient extension. Its zero locus in $F$ consists exactly of the $x$ satisfying the indicated inclusion over $k$: one direction uses membership of the generators and the other uses that evaluation vanishes on the ideal they generate. The assumed vanishing of $P$ on this zero locus implies $P\in\sqrt J$ by the Nullstellensatz.
The evaluation identity P.M69660 81–82 puts $J$ in the prime ideal $I_F(j(z))$, since every original relation stays zero after applying $j$. Hence $\sqrt J\subseteq I_F(j(z))$, proving the reverse implication. This does not require $J$ itself to be prime or to equal the larger evaluation ideal. Compare [reading `up`](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L108-L119).

**The finitely generated field and the nonconstant witness.** Before using `up`, P.M14100 58 applies [P.M69660 50–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L50-L56). For $\zeta=(\eta,\xi)$ set $K_0=k(\zeta)$ in the original ambient field, and take the same coordinates as elements of this subfield. Their evaluation ideal agrees with $I_k(\zeta)$ because the inclusion of $K_0$ is injective and commutes with evaluation. The original subfield $W$ is contained in $K_0$, giving its specified embedding $i$. Since $W$ is not the bottom field, choose $u\in W$ outside the bottom field of the ambient extension. If $i(u)$ were an image of an element of $k$ in $K_0$, applying the inclusion into the ambient field would contradict that choice. Thus $i(u)$ is nonconstant in $K_0$. The tuple $z$ generates $K_0$, so finiteness of its index set proves finite generation for the application of `up`. No change of the evaluation ideal occurs in this construction.

**Use the generic evaluation test for the new model.** P.M14100 64–79 replaces the index set of $z$ by $\operatorname{Fin}(|\sigma|)$ via the finite-type equivalence $e$. In the new fibre the parameter set is empty and the defining equations are exactly the size-$U(25,g_0)$ relations of $z$, renamed by $e$ and the inclusion into the point block. A point $x$ of this fibre satisfies every such renamed relation. Pulling it back along $e$, the bounded-generation result for $I_k(z)$ implies that all relations of $z$ vanish at the pulled-back tuple. Conversely the full ideal inclusion implies each defining equation vanishes, by the renaming evaluation identity. The two directions establish the hypothesis required by the bounded-subfield presentation theorem:
$$
P(j(z\circ e^{-1}))=0
\iff P(x)=0\text{ for every point }x\text{ of the new fibre}.
$$
Here $P$ has coefficients in the larger field $F$ and the equivalence is the application of `up` just proved. In particular the defining equations are not being declared to generate the full larger-field evaluation kernel without proof. The general-type subfield to be parametrized is $F(j(i(W)))$, obtained by the supplied general-type base-change theorem. The generation equality for $z$ and the inclusion $i(W)\subseteq K_0$ verify containment in the field generated by the new generic tuple. This is why the bounded-subfield theorem applies with no parameters at this stage.

#### Descending the bounded ratio presentation and its nontriviality

The coefficient replacement at P.M14100 80–86 invokes two different lemmas from P.M69660. Neither requires that the entire enlarged field be algebraic over the algebraic-number coefficient field. Only the particular coefficients in the chosen bounded presentation have that property.

**The empty-parameter coefficient condition.** Write $k=\overline{\mathbb Q}$ and let $F$ denote the larger algebraically closed field in P.M14100. In [P.M69660 120–135](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L120-L135), original `v485831`, the size bound satisfies $1\le g$. The distinguished coordinate is indexed by $\operatorname{Option}(\varnothing)$, which is a singleton. A bounded witness for the algebraicity of a coefficient $a\in F$ consists of a polynomial $P$ over $k$ of size $g$ whose evaluation at $a$ is zero, together with $a'$ at which its evaluation is nonzero. Sending the unique variable to the indeterminate of a univariate polynomial gives $p\in k[T]$ satisfying $p(a)=0$ and $p(a')\ne0$. In particular $p\ne0$, so $a$ is algebraic over $k$. Since $k$ is algebraically closed, the constant-lift lemma gives $c\in k$ with image $a$.
The source also needs a bound on $c$, not just its existence. Rename $P$ along the injective map $\operatorname{Option}(\varnothing)\to\operatorname{Unit}$. This preserves the size bound, and the renamed polynomial is nonzero because evaluation at $a'$ was nonzero. Evaluation at $c$ is zero: after embedding into $F$ this is the original vanishing at $a$, and the embedding is injective. The nonzero-relation clause of the polynomial-closure input gives the exceptional-number bound at $U(1,g)$ for $c$. This proves exactly the coefficient assertion used in the empty-parameter model.

**Lift a whole polynomial without increasing the degree.** For [P.M69660 136–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L136-L147), suppose $a$ is a polynomial over $F$ of total degree at most $g$, and each coefficient has an exceptional-number lift $c_\alpha$ of size $g$. Define
$$
b=\sum_{\alpha\in\operatorname{supp}a}c_\alpha X^\alpha\in k[X].
$$
Coefficient extension sends $b$ to $a$ by the expansion of a polynomial as its finite sum of monomials. Injectivity of coefficient extension implies equality of supports, hence equality of total degrees. For every exponent, including those outside the support, the coefficient of $b$ is the chosen $c_\alpha$: both have the same image in $F$, and the embedding is injective. Thus $b$ has the required bounded-coefficient predicate at $g$. See [reading coefficient lift](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L125-L152).
Write $g_1=U(25,g_0)$. The bounded-subfield theorem gives coefficient witnesses of size at most $C_2(g_1)$. In P.M14100 80–83 the proof increases that bound to $C_2(g_1)+g_1$ before applying the empty-parameter result. This gives the exceptional-number bound $U(1,C_2(g_1)+g_1)$. The lifted polynomials consequently have size at most $g_2$. The variable equivalence used to replace the finite index set by $\operatorname{Fin}(|\sigma|)$ is inverted when renaming these lifted polynomials back. This is the precise sequence of maps underlying the identity
$$
a_o(j(z\circ e^{-1}))=j((\operatorname{rename}_{e^{-1}} b_o)(z)).
$$
In particular nonvanishing of the original denominator implies nonvanishing of its lift at $z$; the equality of fields generated by ratios then follows from compatibility of $j$ with division.

**Descend general type of the field generated by the ratios.** The theorem [P.M69660 84–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L84-L100), original `v037707`, starts from general type of $F(j(w))$, preservation of algebraic independence by $j$, and a nonconstant $u\in K_0$ with $j(u)\in F(j(w))$. Let $W_0=k(w)$ inside $K_0$. The field $F(j(w))$ equals $F(j(W_0))$ by the image-of-adjoin lemma. Restrict $j$ to the embedding of $W_0$ into this latter field. It is finitely generated over $k$ because the tuple $w$ is finite.
Choose a transcendence basis of $W_0/k$. Its image under the restricted embedding is independent over $F$. It also algebraically generates $F(j(W_0))$ over $F$, since all images of elements of $W_0$ are algebraic over the field generated by the basis images and $F$. Thus the relative transcendence degrees agree. The general-type descent input applies to this embedding, with the generation equality and the relative transcendence-degree equality as separate hypotheses. This proves general type of $W_0/k$.

The second assertion of `v037707` is that $W_0\ne k$. If $W_0$ were the bottom field, then $F(j(W_0))$ would also be the bottom field over $F$, and $j(u)$ would belong to the image of $F$. But $u$ is not in the image of the algebraically closed field $k$. Hence $u$ is transcendental over $k$. Apply preservation of algebraic independence to the singleton tuple with entry $u$: its image is transcendental over $F$, contradicting $j(u)\in F$. This argument avoids claiming that the equality of generated fields after scalar extension implies equality of the two original subfields. Compare [reading descent and nontriviality](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L89-L105).

#### How the final separator uses only bounded agreement

The argument in [P.M69660 148–182](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L148-L182), original `fin`, uses finite index sets $\sigma$ and $\mu$ for the coordinates and ratios respectively. It starts with $k=\overline{\mathbb Q}$, an ideal $I$ generated by polynomials of size $g$, and a tuple $z$ with $\mathfrak p=I_k(z)$ a minimal prime over $I$. Here the coefficients of the ratio numerators and denominator belong to a specified intermediate field $E$ of $k/\mathbb Q$; this is the field in which the exceptional points are required to lie. Write
$$
d=a_{\mathrm{none}},\quad b_i=a_{\mathrm{some}(i)},\qquad
d(z)\ne0,\quad d(z)w_i=b_i(z).
$$
Every $a_o$ has size $g$. The lattice-model polynomial $Q$ has size $g$, satisfies $Q(w)\ne0$, and vanishes on every tuple $v$ over $E$ with $I_k(w)\subseteq I_k(v)$. The goal is a polynomial on the original $z$ variables, rather than on the ratio variables, which vanishes on all points over $E$ annihilating $I$ and is nonzero at $z$.

**Bound the joint evaluation ideal.** The bounded-minimal-prime input gives generation of $\mathfrak p$ by its polynomials of size $U(25,g)$. Regard each coordinate of $(z,w)$ as a bounded rational expression in $z$. For a coordinate $z_j$, use numerator $X_j$ and denominator $1$. For a coordinate $w_i$, use $b_i$ and $d$, with the nonzero-denominator and cross-multiplication conditions above. All those expressions satisfy the size condition at $U(25,g)$. Apply the first clause of the bounded-tuple/ideal input at that size: the resulting tuple is bounded at $U(35,U(25,g))=U(60,g)$, so
$$
I_k(z,w)=\langle A\in I_k(z,w):\operatorname{size}(A)\le U(60,g)\rangle.
$$
This is the full joint ideal, not merely the ideal generated by the ratio equations. The variable-count hypothesis of `fin` is $|\sigma|+|\sigma\sqcup\mu|\le g$ and the lower bound $2\le g$ is used throughout the application of the closure inputs.

**Construct the polynomial before considering a candidate point.** Use the prime-ideal divisibility clause of the closure input on $\mathfrak p$ with budget $U(69,g)$. It supplies $P\notin\mathfrak p$ of size $U(71,g)$ such that every size-$U(69,g)$ polynomial outside $\mathfrak p$ divides $P$. This is a finite-product type separator built from all the relevant nonrelations; no choice of a candidate $y$ is involved in it.
Now suppose $y$ is a tuple over $E$ with $I\subseteq I_k(y)$ but $P(y)\ne0$. If a polynomial $A$ of size $U(69,g)$ vanished at $y$ and did not belong to $\mathfrak p$, the divisibility conclusion would give $P=AB$ for some $B$. Evaluation at $y$ would then give $P(y)=0$, a contradiction. Thus every such bounded relation of $y$ belongs to $\mathfrak p$.

**Obtain one full inclusion by minimality.** The ideal $I_k(y)$ is prime, so choose $\mathfrak q\in I.\operatorname{minimalPrimes}$ with $\mathfrak q\subseteq I_k(y)$. The same minimal-prime bound used above says that $\mathfrak q$ is generated by its size-$U(25,g)$ members. Each such generator vanishes at $y$ and can be viewed as a polynomial of size $U(69,g)$. The preceding divisibility argument puts it in $\mathfrak p$. Hence $\mathfrak q\subseteq\mathfrak p$. Minimality of $\mathfrak p$ over $I$ forces $\mathfrak q=\mathfrak p$.
Consequently $\mathfrak p\subseteq I_k(y)$. Combined with the bounded reverse implication, this shows that $z$ and $y$ agree on vanishing of every polynomial at size $U(69,g)$. It is important that the source does not deduce equality of the full ideals $I_k(y)$ and $\mathfrak p$. The only full inclusion needed is the one from $\mathfrak p$ to $I_k(y)$.

**Extend the bounded equivalence, then recover the ratios.** The equivalence-extension input at size $U(60,g)$ needs initial agreement at $U(9,U(60,g))=U(69,g)$. The condition just proved is precisely this input. It gives a tuple $w'$ over $k$ such that $(y,w')$ and $(z,w)$ agree on vanishing at size $U(60,g)$. By bounded generation of the joint ideal, this entails
$$
I_k(z,w)\subseteq I_k(y,w').
$$
The inclusion applies in particular to the polynomial
$$
\operatorname{rename}_{\mathrm{inl}}(d)X_{\mathrm{inr}(i)}
-\operatorname{rename}_{\mathrm{inl}}(b_i),
$$
which belongs to $I_k(z,w)$ by the assumed ratio identity. The denominator satisfies $d(y)\ne0$ by the original bounded equivalence of $z,y$, because $d$ has size at most $g$ and $d(z)\ne0$. Thus the transported equation determines each new coordinate:
$$
w'_i=b_i(y)/d(y).
$$
All coefficients of $a_o$ and all coordinates of $y$ belong to $E$, so every polynomial evaluation $a_o(y)$ belongs to $E$, and division by the nonzero denominator gives $w'_i\in E$. This conclusion is not part of the equivalence-extension theorem. It follows afterward from the ratio equations and the prescribed coefficient field.

**Apply the lattice obstruction and reflect its vanishing.** Restrict the full joint ideal inclusion to the ratio block to get $I_k(w)\subseteq I_k(w')$. By the assumed vanishing condition for $Q$, one has $Q(w')=0$. Rename $Q$ into the joint variables along the inclusion of the ratio block. Its size is at most $U(60,g)$: the original size is at most $g$, and the bounded renaming lemma applies with the given variable count. The bounded equivalence of $(y,w')$ and $(z,w)$ therefore reflects this vanishing back to the original tuple, so $Q(w)=0$. This contradicts the nonvanishing hypothesis. No full reverse inclusion of joint ideals was used.
We conclude that the single previously chosen $P$ vanishes at every admissible $y$ over $E$. Its nonvanishing at $z$ and size at most $U(71,g)$ were built into its construction. In P.M14100 94–100 instantiate $g=g_4$ and $E$ with the exceptional field of the lattice input at $U(35,g_2)$. The coefficients of the lifted ratios have the exceptional-number bound $g_2$ and therefore lie in that field by the stated inclusion. The same field contains the rational numbers. Thus the ideal inclusion established for each rational parameter/point array suffices for the vanishing conclusion. Equality of the original evaluation ideal with $I_k(z)$ gives nonvanishing at the original generic array.
See [reading `fin`](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L153-L187) and the [assembly](../Edition/P/UniformPoints/L/LatticeModelPointBoundAssembly.lean#L85-L105). The two bounded inputs used here are `tupleAndIdealClosureBounds` and `equivalenceExtension` in the [reading framework](../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L42-L60); their budgets are distinct from the ordinary total-degree bound.

#### The bounded prime-witness theorem behind the separator

The three clauses of the tuple-and-ideal closure theorem used in the preceding argument are supplied by [P.M53478 123–138](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L123-L138), original `w592177`. Its inputs are the prime-witness theorem, bounds for fibre ideals, extension of bounded equivalence, realization of prime ideals in a common field, and the polynomial-closure estimates. We follow the clauses concerning bounded rational expressions, minimal primes and common multiples. The other two clauses, concerning degree-generated ideals under coordinate restriction and transcendental adjunction, are not invoked by P.M69660 148–182.

**Contraction of an extended ideal.** In [P.M58764 11–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58764.lean#L11-L44), original `w583878`, let $k\subseteq L$ be fields, let $J\subseteq k[X]$ be an ideal, and denote coefficient extension by $\iota:k[X]\to L[X]$. The theorem establishes
$$
\iota(P)\in\langle\iota(J)\rangle_{L[X]}
\quad\Longrightarrow\quad P\in J.
$$
For this purpose choose a $k$-linear left inverse $\ell:L\to k$ of the scalar embedding, and define
$$
r(f)=\sum_{m\in\operatorname{supp}f}\ell(f_m)X^m.
$$
For an exponent outside the support the formula for its coefficient still holds, since $\ell(0)=0$. Coefficientwise additivity makes $r$ additive. Crucially, the source proves the mixed product rule
$$
r(A\iota(Q))=r(A)Q
\qquad(A\in L[X],\ Q\in k[X]).
$$
Indeed, the coefficient at $m$ on the left is the image under $\ell$ of a sum of products $A_i\iota(Q_j)$ for $i+j=m$. Linearity over $k$ moves each $Q_j$ outside $\ell$, giving exactly the coefficient on the right. The rule does not assert $r(AB)=r(A)r(B)$ for arbitrary polynomials over $L$.

For $f\in\langle\iota(J)\rangle$, prove the stronger claim $r(Af)\in J$ for every multiplier $A\in L[X]$. For a generator $f=\iota(Q)$ with $Q\in J$, this is the mixed product rule followed by ideal closure under multiplication. The zero case is immediate. For sums, distribute $A$ and use additivity of $r$ and closure of $J$ under addition. For multiplication by $B\in L[X]$, absorb $B$ into the arbitrary multiplier by associativity and use the induction hypothesis. These are the cases of the ideal-span induction in lines 29–42. Finally take $A=1$, $f=\iota(P)$: the left inverse property gives $r(\iota(P))=P$ coefficientwise. This proves the contraction assertion without assuming a field retraction.

**Choose a bounded prime in the larger algebraically closed field.** In [P.M58764 46–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58764.lean#L46-L79), original `w435437`, the coefficient field is $k=\overline{\mathbb Q}$ and the number of coordinates satisfies $|\sigma|\le g$. A set $S$ of tuples in an extension $K/k$ is invariant under equality of the size-$g$ vanishing tests (the section-defect predicate), and $z\in S$. Embed $K$ over $k$ into an uncountable algebraically closed field $L$ by the common-field input. In $L^\sigma$ consider the set
$$
A=\{x:\operatorname{Condition}_g(x,z)\},
$$
where $z$ is evaluated in $K$ and $x$ in $L$. The source treats this as a section in variables $\operatorname{Empty}\sqcup\sigma$. Agreement at size $g+1$ on that index set entails agreement at size $g$ on $\sigma$: rename each test by the injection of the point variables, and use the size-preserving renaming at the enlarged budget. Transitivity of bounded equivalence now proves invariance of the empty-parameter section at size $g+1$.
The fibre-ideal bound for an empty parameter type supplies, for each minimal prime $\mathfrak q$ of $I_L(A)$, the generation equality
$$
\mathfrak q=
\langle\iota(Q):\iota(Q)\in\mathfrak q,\,
                 \operatorname{size}(Q)\le U(15,g+1)\rangle.
$$
Since the image of $z$ belongs to $A$, $I_L(A)$ is contained in its evaluation ideal over $L$. This latter ideal is prime. Choose a minimal prime $\mathfrak q$ below it and set $\mathfrak p=\iota^{-1}(\mathfrak q)$. Contraction of a prime is prime. Moreover $\mathfrak p\subseteq I_k(z)$, since evaluation after embedding commutes with coefficient extension and the embedding is injective.

Let $J$ be the ideal over $k$ generated by the size-$U(15,g+1)$ elements of $\mathfrak p$. Each generator of the displayed ideal over $L$ comes from $J$, so for every $P\in\mathfrak p$ one has $\iota(P)\in\langle\iota(J)\rangle$. The preceding contraction lemma yields $P\in J$. Conversely $J\subseteq\mathfrak p$ by construction. Thus $\mathfrak p$ is generated by its bounded members. The proof enlarges the budget from $U(15,g+1)$ to $U(20,g)$ using $g+1\le U(1,g)$ and the composition and monotonicity rules. This is the prime-witness bound; the enlargement does not involve the size of the ambient field.

**Why this prime controls membership in the original invariant set.** Suppose a tuple $z'$ over $K$ satisfies the framework condition at size $g$ for $\mathfrak p$. That condition has two parts: $\mathfrak p\subseteq I_k(z')$ and every size-$g$ relation at $z'$ belongs to $\mathfrak p$.
For a size-$g$ polynomial $P$ with $P(z)=0$, every $x\in A$ satisfies $P(x)=0$ by its defining equivalence. Therefore $\iota(P)\in I_L(A)\subseteq\mathfrak q$, hence $P\in\mathfrak p$ and $P(z')=0$. Conversely, $P(z')=0$ implies $P\in\mathfrak p\subseteq I_k(z)$. So $z'$ and $z$ agree on all the size-$g$ tests, and the section-defect hypothesis for $S$ gives $z'\in S$. In particular the new bounded prime supplies an implication into $S$; the theorem does not assert that every point of $V(\mathfrak p)$ belongs to $S$.
See [reading prime-witness theorem](../Edition/P/AdditionalResults/B/BoundedPrimeWitnessesForInvariantSets.lean#L16-L84). This is the earlier theorem called by the maximal-defect argument below.

#### Why the two closure budgets are sufficient

**Turn a maximal specialization condition into bounded generation.** In [P.M53478 32–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L32-L38), original `v540313`, assume $|\sigma|\le g$ and suppose every prime ideal over $k$ in the given variable set is realized by a tuple in the ambient field. Let $z$ lie in a size-$g$ invariant set $S$ and assume that
$$
z'\in S,\ I_k(z')\subseteq I_k(z)
\ \Longrightarrow\ I_k(z)\subseteq I_k(z').
$$
The prime-witness theorem just proved gives a prime $\mathfrak p\subseteq I_k(z)$ generated in size $U(20,g)$. Realize $\mathfrak p=I_k(z')$. Since the framework condition for a tuple relative to its own ideal is automatic, the membership conclusion of the prime-witness theorem yields $z'\in S$. The maximal-specialization hypothesis then gives $I_k(z)\subseteq\mathfrak p$, so equality holds. This proves bounded generation of $I_k(z)$ at $U(20,g)$.

For the minimal-prime clause of P.M53478 129–131 let $I$ be generated in size $g$ and $\mathfrak p$ a minimal prime over it. Embed the coefficient field and the ambient field into the common algebraically closed field $L$ with prime realization, and realize $\mathfrak p=I_k(z)$. Take
$$
S=\{x\in L^\sigma:I\subseteq I_k(x)\}.
$$
Agreement on size-$g$ vanishing tests preserves membership in this set because the bounded generators of $I$ vanish on it. If $I_k(z')\subseteq I_k(z)$ for $z'\in S$, then $I\subseteq I_k(z')\subseteq\mathfrak p$ and $I_k(z')$ is prime. Minimality of $\mathfrak p$ gives equality. Thus the hypothesis of the maximal-defect lemma holds and gives generation at $U(20,g)$. The source increases this to $U(25,g)$ in the exported clause. It is this clause that is used twice in P.M69660 157 and 169: for the original prime and for the candidate prime below $I_k(y)$.

**A projected set encoding rational expressions.** For the first closure clause let $a\in K^\sigma$ have bounded defect tuple at $g$ and $b\in K^\kappa$. For every coordinate of $b$ choose polynomials $p_l,q_l$ of size $g$ with
$$
q_l(a)\ne0,\qquad q_l(a)b_l=p_l(a).
$$
Assume $|\sigma|+|\kappa|\le g$, as required by the input. The proof of [P.M53478 48–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L48-L82) (original `w373349`) uses a common algebraically closed extension $j:K\to L$ with prime realization. Embedding preserves every evaluation kernel over $k$, by the identity $P(j(z))=j(P(z))$.
Define the relation on a potential image tuple $w$ and a source tuple $z$ over $L$ by
$$
R(w,z):\quad I_k(a)\subseteq I_k(z),\qquad
q_l(z)\ne0,\quad q_l(z)w_l=p_l(z)\quad(l\in\kappa).
$$
This relation is invariant under agreement at size $U(3,g)$ on the joined variables $(w,z)$. For the ideal inclusion it suffices to preserve the vanishing of the size-$g$ generators of $I_k(a)$: renamed into the $z$ block they have size at most $U(1,g)$. For the denominator condition use the very same renaming and reflect vanishing in the reverse direction.
For each ratio equality the relevant joint polynomial is
$$
X_{\mathrm{inl}(l)}\operatorname{rename}_{\mathrm{inr}}q_l
   -\operatorname{rename}_{\mathrm{inr}}p_l.
$$
The two-factor sum and product bounds of P.M53478 27–31 are obtained from the finite-sum/product input with a family indexed by $\operatorname{Fin}(2)$. Both renamed polynomials and the coordinate polynomial fit the first budget $U(1,g)$. Apply the product bound to the first term and to the second term with coefficient $-1$, then the sum bound. The resulting size is at most $U(3,g)$, with the variable count plus two absorbed using $g+65536\le U(1,g)$. This proves that agreement at the stated size preserves the equality.
Now project onto the $w$ variables. The general projection lemma P.M53478 45–47 applies the equivalence-extension input with base tuple $w$ and extra tuple $z$. If $w,w'$ agree at $U(9,U(3,g))=U(12,g)$ and $z$ witnesses $R(w,z)$, it supplies $z'$ with the joint agreement at $U(3,g)$, hence $R(w',z')$. Thus the set
$$
B=\{w:\exists z,\ R(w,z)\}
$$
has section-defect bound $U(12,g)$. This step uses a field in which the equivalence-extension input applies, which is why the common algebraically closed extension was chosen.

**Clear denominators for arbitrary relations, without a size bound on them.** The tuple $j(b)$ lies in $B$ with witness $j(a)$. To apply the maximal-defect lemma to this point, it is enough to prove the stronger assertion that $I_k(j(b))\subseteq I_k(w)$ for every $w\in B$.
Take an arbitrary polynomial $P$ in the image variables, not necessarily bounded. The lemma [P.M53478 12–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L12-L25), original `w029846`, constructs polynomials $D,Q$ in the source variables so that for every field and tuples obeying the ratio equations,
$$
D(z)\ne0,\qquad D(z)P(w)=Q(z).
$$
The construction is by induction on $P$:
- for a constant $c$, take $(D,Q)=(1,c)$;
- for a sum with inductive pairs $(D_1,Q_1)$ and $(D_2,Q_2)$, take $(D_1D_2,D_2Q_1+D_1Q_2)$;
- for a product of a polynomial with the variable $X_l$, take $(D_1q_l,Q_1p_l)$.

In each case nonvanishing of the new denominator is a product of the preceding nonvanishing assumptions. The evaluation identity follows by the corresponding multiplication and addition identities in the field. This construction makes no assertion about the size of $D,Q$; it must work even when $P$ has arbitrarily large degree.
If $P(j(b))=0$, injectivity of $j$ gives $P(b)=0$. Apply the identity to $(a,b)$ to obtain $Q(a)=0$. For a witness $R(w,z)$, the full inclusion $I_k(a)\subseteq I_k(z)$ implies $Q(z)=0$. Apply the identity again; since $D(z)\ne0$, cancel it to conclude $P(w)=0$. This proves the stronger assertion for all $w\in B$.
The maximal-defect lemma now gives generation of $I_k(j(b))$ in size $U(20,U(12,g))=U(32,g)$. Increase the budget to $U(35,g)$ and reflect the evaluation ideal back along $j$. The cardinality part of the bounded-tuple predicate follows from $|\kappa|\le g\le U(35,g)$. This is the first clause of the closure input used to bound the joint tuple $(z,w)$ at $U(60,g)$ in P.M69660.
See [reading denominator and maximal-defect lemmas](../Edition/P/AdditionalResults/C/ClosureBoundsForTuplesAndIdeals.lean#L18-L44), [reading rational tuple proof](../Edition/P/AdditionalResults/C/ClosureBoundsForTuplesAndIdeals.lean#L51-L88), and [reading minimal-prime assembly](../Edition/P/AdditionalResults/C/ClosureBoundsForTuplesAndIdeals.lean#L129-L144).

**The common multiple avoids the prime and has bounded size.** In P.M53478 39–43 the lemma `all` uses the finite family of all size-$g$ polynomials in the given variable set. The polynomial-closure bound says that this family has cardinality at most $U(1,g)$. The auxiliary counting lemma [P.M80827 19–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L19-L32), original `w361913`, is the reason the cardinality budget suffices even after allowing for the original variable count.
Let $T$ be a set of polynomials of extended cardinality at most $n$, containing every constant polynomial $C(i)$ for natural integers $i<g$, and let $M$ be a multiplicatively closed submonoid containing $1$. The cardinality bound makes $T$ finite. In characteristic zero the constant polynomials just listed are distinct, so their finite set $Z$ has cardinality $g$. Remove $Z$ from $T$ and then keep only members of $M$; denote the resulting finite set by $F$. The source proves
$$
g+|F|\le |T|\le n.
$$
The product $P=\prod_{f\in F}f$ belongs to $M$. Any nonzero polynomial $Q\in T\cap M$ either occurs as a factor in this product, or belongs to $Z$. In the latter case it is a nonzero constant over a field and thus a unit, so it divides the product as well. This argument does not include zero among the required divisors. For $M$ the complement of a prime it is already excluded by the ideal property.
Apply this lemma with $T$ the size-$g$ polynomials and $n=U(1,g)$. The small constants belong to $T$ by the bounded-number predicate for integer coefficients and the constant-polynomial bound. Each retained factor still has size $g$, hence size $U(1,g)$. Since $|\sigma|\le g$, the inequality $|\sigma|+|F|\le U(1,g)$ permits the finite-product estimate at $U(1,g)$, giving size $U(2,g)$ for $P$. This proves `all`; its divisibility conclusion is independent of the later candidate tuple.
Taking $M$ to be the prime complement proves exactly the third clause of the tuple-and-ideal closure input that is needed for the separator. The homogeneous variant in lines 134–138 takes instead the submonoid of homogeneous polynomials outside the prime: products remain homogeneous with degrees added, and $1$ is homogeneous of degree zero. It is not needed for P.M69660, which uses the unrestricted variant. See [reading common-multiple proof](../Edition/P/AdditionalResults/C/ClosureBoundsForTuplesAndIdeals.lean#L45-L49) and [reading finite-product lemma](../Edition/P/AdditionalResults/P/PolynomialProjectionAndKernelDescent.lean#L25-L38).

#### The final indexed growth estimate for the lattice obstruction

The numerical part of P.M14100 uses [P.M69660 184–198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L184-L198), original `w375114`. Here the predicates on $C_1,C_2,C_3$ bound their values at every natural-number input, by $\operatorname{ackIterate}(8,100,-)$, $\operatorname{ackIterate}(7,100^4,-)$ and $\operatorname{ackIterate}(19,100^2,-)$ respectively. The uniform growth bound is $U(i,x)\le\operatorname{ackIterate}(7,21i,x)$.
For clarity set $A(j,x)=\operatorname{ackIterate}(19,j,x)$ and use $\operatorname{Control}_{19}(j,s,x)$ for the source's relation $x\le A(j,s)$. The proof chooses the three budgets of the main assembly by equality and names the additional intermediates
$$
g_1=U(25,g_0),\qquad g_3=U(35,g_2).
$$
The growth computation is not a comparison of $C_i$ with one another. At each call the pointwise bound is evaluated at its actual input, whose own indexed bound has already been established.
- Line 188 promotes the level-8 estimate for $C_1(s)$ to level 19 at index $100$.
- Line 189 combines this with the index-zero bound for $s$ and the indexed multiplication, addition and successor estimates. It gives $\operatorname{Control}_{19}(105,s,3(s+C_1(s)s)+C_1(s)+4)$, i.e. the bound for $g_0$.
- Line 191 composes the estimate for $U(25,g_0)$, of iteration index $21\cdot25=525$ at level 7, with the bound for $g_0$. The result is enlarged to $\operatorname{Control}_{19}(1000,s,g_1)$.
- Line 193 bounds the constant $100^4$ at index $2$, using the indexed power rule. In line 194 this is used as the bound on an iteration index in the lower-level iteration estimate for $C_2(g_1)$. Promoting level 7 to level 18, and then using the level-19 rule for iteration counts, gives $\operatorname{Control}_{19}(1002,s,C_2(g_1))$.
- Line 195 first bounds $C_2(g_1)+g_1$ by indexed addition. It then composes the pointwise estimates for $U(1,-)$ and $U(35,-)$ with that bound and enlarges the resulting index to $2000$. This proves $\operatorname{Control}_{19}(2000,s,g_3)$, where $g_2=U(1,C_2(g_1)+g_1)$.
- Line 197 composes the bound for $C_3(g_3)$ at index $100^2=10000$ with the index $2000$ bound for $g_3$. This gives $\operatorname{Control}_{19}(12000,s,C_3(g_3))$.
- Finally $g_4=C_3(g_3)+g_3$. Indexed addition and the bound for $U(71,-)$ with index $21\cdot71=1491$ at level 7 give the conclusion after increasing the index to $100^3$.

The separate variable-count estimate in P.M14100 32–38 uses $n\le C_1(s)$ and $N\le s$ to get $|\sigma|\le s+C_1(s)s$ for the combined parameter and row type. The next presentation has $|\sigma|+1$ ratio slots. The budget $g_0=3(s+C_1(s)s)+C_1(s)+4$ gives $3|\sigma|+1\le g_0\le g_4$, which covers the joint variable count in `fin`. The inequalities $g_0\le U(25,g_0)\le g_2\le U(35,g_2)\le g_4\le U(71,g_4)$ follow from the definitions and the lower bound for $U$. They allow the final number of rows, already at most $C_1(s)\le g_0$, to share the same bound as the polynomial size. This establishes both bound clauses in `PolynomialObstructionOnFiberPower`, not merely the estimate for total degree. See [reading indexed growth argument](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L189-L203).

### The degree-generated projection and transcendental-adjunction clauses

The other two clauses of the tuple-and-ideal closure input
[P.M89610 54–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L54-L55) concern coordinate projection and transcendental adjunction.
The projection clause is used in P.M53525 69–73. Both clauses differ from the bounded rational-expression
clause used in the lattice argument. For the projection clause
only the degree of the ideal generators is bounded: there is no
initial restriction on their coefficients beyond belonging to
$k_0=\overline{\mathbb Q}$.

**A fixed array of equations for a degree-generated ideal.**
In [P.M80827 33–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L33-L53), the lemma
`v513519` takes a field extension $K/k$, a finite index set
$\sigma$, and a family $T\subseteq k[X_\sigma]$ of polynomials
of total degree at most $g$.
Put $D=\sigma\to\operatorname{Fin}(g+1)$, the box of exponent
vectors with individual exponents at most $g$.
Define the linear map
$$
\Phi:k^D\longrightarrow k[X_\sigma],\qquad
\Phi(c)=\sum_{m\in D}c_m\prod_{s\in\sigma}X_s^{m_s}.
$$
Every member of $T$ belongs to its range: write it as a sum
over its support, and for each exponent vector in the support
use the total-degree bound to realize it as a member of $D$.
The box may contain exponents whose total degree is greater
than $g$; this is permitted in the construction.

Let $J=(T)$ and let $W=\Phi^{-1}(J)$, considered as a
$k$-linear subspace of $k^D$.
The inclusion $W\hookrightarrow k^D$ is injective.
The linear left-inverse theorem gives a linear map
$\pi:k^D\to W$ whose restriction to $W$ is the identity.
For the coordinate unit vector $u_i$ at $i\in D$,
write $e_i=\pi(u_i)\in W$, viewed as a coefficient vector.
The polynomial $\Phi(e_i)$ belongs to $J$ by construction.
The evaluation formula in lines 38–39 is
$$
\operatorname{ev}_z\Phi(c)
=\sum_{m\in D}c_m\prod_{s\in\sigma}z_s^{m_s},
$$
where the coefficients on the right are embedded into $K$.

If $J$ lies in the evaluation kernel at $z$, every one of
the polynomials $\Phi(e_i)$ vanishes there.
Conversely suppose that all these polynomials vanish.
For $P\in T$ choose $c$ with $\Phi(c)=P$ using the range
argument above. Then $c\in W$.
Applying $\pi$ to the coordinate decomposition of $c$
and using its left-inverse property gives
$$
c=\sum_{i\in D}c_i e_i.
$$
Consequently $\Phi(c)$ is a linear combination of the
$\Phi(e_i)$ and its evaluation at $z$ is zero.
All members of $T$ vanish, so $J$ is contained in the kernel.
Thus the source obtains a fixed $D\times D$ matrix
$e=(e_{i,m})$ of coefficients over $k$ with the exact equivalence
$$
J\subseteq I_k(z)
\quad\Longleftrightarrow\quad
\forall i\in D,\
\sum_{m\in D}e_{i,m}\prod_{s\in\sigma}z_s^{m_s}=0.
$$
This does not bound the arithmetic sizes of the entries of $e$.
They will instead be put into the parameter tuple of a
bounded polynomial test. The number of rows is $|D|$,
even if the original defining family is infinite.

**Coefficient functionals and ideal membership.**
For [P.M80827 54–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L54-L65), a $k$-linear
functional $\ell:K\to k$ defines a polynomial over $k$ by
$$
\Lambda_\ell(F)=
\sum_{m\in\operatorname{supp}F}\ell(F_m)X^m
\qquad(F\in K[X_\kappa]).
$$
The coefficient identity `w852079` holds also outside
the support: there the coefficient of $F$ is zero,
and $\ell(0)=0$.
In particular $\Lambda_\ell$ does not enlarge support.
For $x$ over $k$, evaluating each monomial and using
$k$-linearity gives
$$
\operatorname{ev}_x\Lambda_\ell(F)
=\ell\big(\operatorname{ev}_{\bar x}F\big),
$$
where $\bar x$ is the coordinatewise image in $K$.
This is `w488643`; the identity concerns tuples over $k$,
not arbitrary tuples of $K$.

The stronger membership lemma `v467982`
([P.M80827 66–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L66-L87))
takes an ideal $A\subseteq k[X_\kappa]$ and a family
$T\subseteq K[X_\kappa]$, assuming
$\Lambda_\ell(F)\in A$ for every $F\in T$ and every $\ell$.
It proves the same assertion for every $F\in(T)$.
For this, first note the additivity of $\Lambda_\ell$
by the coefficient identity.
The source uses induction over the ideal span: a member
of $T$ is covered by the hypothesis, zero maps to zero,
and addition is handled by closure of $A$ under addition.

For closure under multiplication by an arbitrary polynomial $G$
over $K$, use polynomial induction on $G$.
For a constant $C(c)$, the identity is
$$
\Lambda_\ell(C(c)F)=\Lambda_{\ell\circ(c\cdot-)}(F).
$$
Multiplication by $c$ is a $k$-linear map on $K$,
so the functional on the right is an admissible functional.
This is why the induction hypothesis quantifies over all
functionals, rather than one fixed functional.
The sum case follows from distribution and additivity.
For multiplication by a variable the coefficient shift gives
$$
\Lambda_\ell(X_j GF)=X_j\Lambda_\ell(GF).
$$
For any exponent vector not containing $X_j$, both
coefficients are zero; otherwise both use the same
coefficient at the exponent decreased in the $j$-th slot.
Closure under multiplication in the ideal $A$ completes
this polynomial-induction case.
The argument proves the needed assertion for all elements
of the extended ideal without claiming that $\Lambda_\ell$
itself is multiplicative.

Now if $P\in k[X_\kappa]$ and its coefficient extension
$\bar P$ belongs to $(T)$, choose a $k$-linear left inverse
$\ell_0$ of the embedding $k\to K$.
It exists by injectivity of the corresponding linear map.
For every coefficient, $\ell_0(\bar P_m)=P_m$, so
$\Lambda_{\ell_0}(\bar P)=P$.
The preceding ideal-span conclusion therefore gives $P\in A$.
This is the membership assertion of `v467982`, which will
descend the full ideal rather than just its zero locus.

**Descending the ideal of a coordinate projection.**
In [P.M80827 88–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L88-L102),
`v105279` assumes $k$ algebraically closed, finite $\sigma$,
a prime ideal $\mathfrak p\subseteq k[X_\sigma]$, and a
coordinate map $f:\kappa\to\sigma$.
Let $S\subseteq K^\kappa$ be exactly the image, by restriction
along $f$, of tuples $z$ with $\mathfrak p\subseteq I_k(z)$.
Suppose the vanishing ideal of $S$ over $K$ is generated by
a family $T$ of polynomials of total degree at most $h$.
Define
$$
T_0=\{\Lambda_\ell(F): F\in T,\ \ell\in\operatorname{Hom}_k(K,k)\}.
$$
The goal is equality of ideals over $k$:
$$
(\operatorname{rename}_f)^{-1}(\mathfrak p)=(T_0).
$$
For the first inclusion, take $P$ in the comap ideal.
At any $x\in S$ choose a witness $z$ with $x=z\circ f$.
Evaluating $\bar P$ at $x$ is evaluating
$\operatorname{rename}_f P$ at $z$.
This is zero because the renamed polynomial belongs to
$\mathfrak p$. Thus $\bar P\in I_K(S)=(T)$.
Use `v467982` with $A=(T_0)$; its hypothesis holds
by the definition of $T_0$, giving $P\in(T_0)$.

For the reverse inclusion it suffices to treat a generator
$P=\Lambda_\ell(F)$ with $F\in T$.
Take any $z\in k^\sigma$ on the zero locus of $\mathfrak p$.
The embedded tuple $\bar z$ still annihilates $\mathfrak p$,
by compatibility of algebra maps with evaluation.
Hence $\bar z\circ f\in S$, and $F(\bar z\circ f)=0$.
The coefficient-functional evaluation identity gives
$P(z\circ f)=0$, which is
$(\operatorname{rename}_f P)(z)=0$.
The Nullstellensatz over $k$ identifies the vanishing ideal
of the zero locus of $\mathfrak p$ with $\mathfrak p$ itself,
since the ideal is prime.
It follows that $\operatorname{rename}_f P\in\mathfrak p$,
as required.
Finally $\operatorname{supp}\Lambda_\ell(F)\subseteq
\operatorname{supp}F$, so each member of $T_0$ has total
degree at most $h$.
This descent uses no finiteness assumption on $K/k$ and
does not require the set $S$ to be Zariski closed.

**Producing the bounded generators of the projected ideal.**
In [P.M53478 83–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L83-L120),
`w314679` takes $a:\sigma\to K$, $f:\kappa\to\sigma$,
$|\sigma|+|\kappa|\le g$, and the hypothesis that
$I_{k_0}(a)$ is generated in degree at most $g$.
The common-field input supplies an uncountable algebraically
closed extension $L$ with algebra maps from $K$ and $k_0$.
Use the array lemma for the family of all degree-at-most-$g$
members of $I_{k_0}(a)$, with points taken over $L$.
By the given degree-generation hypothesis their span is the
entire kernel. Let $e$ be the resulting $D\times D$ array,
where $D=\sigma\to\operatorname{Fin}(g+1)$.
For arbitrary arrays $v$ and target coordinates $x$ in $L$,
form the condition that there exists $z:\sigma\to L$ such that
$$
\forall i\in D,\ \sum_{m\in D}v_{i,m}\prod_s z_s^{m_s}=0,
\qquad \forall l\in\kappa,\ x_l=z_{f(l)}.
$$
The parameters of this existential condition are the
$D\times D$ array entries; the target variables are indexed
by $\kappa$, and the witness variables by $\sigma$.
In particular, this uses $|D|^2$ parameter entries, rather
than treating the coefficients of the generators as fixed
bounded coefficients.

The numerical preparation in lines 89–101 gives
$|D|\le N=(g+1)^g$ and
$$
N^2+N+(g+1)^2+(g+1)\le U(1,g).
$$
The first inequality uses $|\sigma|\le g$ and the exact
cardinality of the exponent box.
For the second, the tower-control calculation starts with
$g$ at level zero, bounds $g+1$ at level one and
$(g+1)^g$ at level three.
It bounds the two sums of squares and first powers at
a common level and applies the level-six comparison
with $U(1,g)$ (lines 90–95).
In addition, $|\sigma|g+1\le(g+1)^2$.
The estimates imply
$$
|D|^2+|\kappa|+|\sigma|+|D|+2\le U(1,g).
$$
The extra $|D|$ is needed for the sum-closure input;
the last two slots absorb the elementary equality tests.

Each summand in a universal row equation is represented by
$$
X_{(i,m)}\prod_{s\in\sigma}X_s^{m_s}.
$$
The precise monomial identity and degree estimate are
[P.M80827 9–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L9-L16):
the exponent is the sum of the single coefficient exponent
and the single exponents of the remaining variables.
The degree is $1+\sum_s m_s\le1+|\sigma|g$,
and the coefficient is $1$.
Thus the bounded-monomial lemma applies at $U(1,g)$.
The variable-count inequality above permits the sum closure
for the $|D|$ summands of each row.
The resulting row polynomial satisfies the size predicate at
$U(1,U(1,g))\le U(2,g)$.
No coefficient of the original matrix $e$ appears as a
coefficient of these universal equations.

For the equations $x_l=z_{f(l)}$, the polynomial is
$X_{x_l}-X_{z_{f(l)}}$.
The equality test of
[P.M80827 17–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L17-L18)
identifies its vanishing with the desired coordinate equality.
The two-term closure estimate gives size at most $U(2,g)$
for this polynomial as well.
Therefore the relation on the full array/target/witness tuple
is invariant under bounded agreement at $U(2,g)$.
This is exactly the verification in lines 103–114.

The projection lemma `proj` (P.M53478 45–47) now implies
that the existential condition on the array and target
is invariant at $U(9,U(2,g))$:
extend bounded agreement by the old witness and transfer
the row equations and equality tests.
Fix the parameters to be the actual array $e$ embedded in $L$.
The resulting fibre is the set $S$ of projections of all tuples
annihilating $I_{k_0}(a)$.
The fibre-ideal input bounds the defining degree of its
vanishing ideal over $L$ by
$$
h=U(9,U(9,U(2,g))).
$$
The source uses the clause for the vanishing ideal itself
among the ideal and its minimal primes, not just the
bound on a minimal prime.
There is no need to select a component of the projected set.

Apply the coefficient-functional descent `v105279` to
$\mathfrak p=I_{k_0}(a)$, which is prime as an evaluation
kernel, with the field extension $L/k_0$.
It supplies generators of
$(\operatorname{rename}_f)^{-1}(I_{k_0}(a))$ of degree at most $h$.
For every polynomial $P$ in the target variables,
$$
P(a\circ f)=0
\quad\Longleftrightarrow\quad
(\operatorname{rename}_f P)(a)=0.
$$
Hence the comap ideal is exactly $I_{k_0}(a\circ f)$.
The growth composition rule gives $h\le U(20,g)$.
The degree-generation lemma and its monotonicity
([P.M99259 19–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L19-L22))
turn the constructed family into the asserted degree-generated
predicate at $U(20,g)$.
The argument bounds the degree of generators of the
full projected kernel, not the exceptional-number size
of their coefficients.

**Adjoining a transcendental coordinate.**
The final clause uses `opt` in
[P.M80827 103–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80827.lean#L103-L118).
Let $a:\sigma\to K$ be a tuple over $k$ and assume $t\in K$
is transcendental over $E=k(a)$.
In the option-indexed polynomial ring let $Y=X_{\mathrm{none}}$;
the other variables are indexed by `some`.
The source proves
$$
I_k(t,a)=I_k(a).\,\operatorname{map}(\operatorname{rename}_{\mathrm{some}}).
$$
One inclusion follows directly from the evaluation identity
for renaming: a polynomial vanishing at $a$ still vanishes
after its variables are included in the larger ring.
Thus the mapped ideal is contained in the enlarged kernel.

For the converse take $P$ vanishing at $(t,a)$.
By the option-variable equivalence, write it as
$$
P=\sum_{i\in\operatorname{supp}Q}
\operatorname{rename}_{\mathrm{some}}(Q_i)\,Y^i,
\qquad Q\in k[X_\sigma][Y].
$$
This is the expansion at lines 106–109 obtained from the
univariate support formula.
Lift $a$ to the tuple $b$ inside $E$; the inclusion $E\to K$
takes $b$ to $a$.
For each $R\in k[X_\sigma]$, evaluation of $R$ at $b$
followed by inclusion equals its evaluation at $a$.
Map the coefficients of $Q$ by evaluation at $b$, obtaining
a univariate polynomial $\widetilde Q\in E[Y]$.
The original vanishing of $P$ says precisely
$\widetilde Q(t)=0$ in $K$, by evaluating the displayed
expansion term by term.
If $\widetilde Q$ were nonzero, it would give an algebraic
relation of $t$ over $E$, contrary to transcendence.
Thus $\widetilde Q=0$ as a polynomial.
Taking every coefficient gives $Q_i(b)=0$, hence
$Q_i(a)=0$ after inclusion.
Each $\operatorname{rename}_{\mathrm{some}}(Q_i)$ belongs
to the mapped ideal, and multiplication by $Y^i$ and
summation preserve ideal membership.
Therefore $P$ lies in that mapped ideal.
No additional generator involving the new variable is
needed.

In the final assembly [P.M53478 125–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L125-L128),
take $k=k_0$. Assume that $t$ is transcendental over $k_0(a)$ and that $a$ satisfies the bounded-defect predicate at $g$.
The latter gives $|\sigma|\le g$ and generation of $I_{k_0}(a)$
by its size-$g$ members.
The preceding identity and the map-of-span identity show
that the new evaluation kernel is generated by the images
of those members under `rename some`.
Each has size at most $g+1$: enlarge the original budget
by one, then use the size-preserving injective-renaming
lemma for `some` with its positive budget.
The new tuple has $|\operatorname{Option}(\sigma)|=|\sigma|+1$
coordinates, at most $g+1$.
These two conclusions give the bounded-defect predicate
at $g+1$, which is the fifth clause of the closure input.
Unlike the degree-only projection conclusion, this clause
preserves a bound on both degree and coefficient size.

See the [reading array and coefficient-functional proofs](../Edition/P/AdditionalResults/P/PolynomialProjectionAndKernelDescent.lean#L39-L93),
[ideal projection and transcendental adjunction](../Edition/P/AdditionalResults/P/PolynomialProjectionAndKernelDescent.lean#L94-L124),
and [degree-generated projection and the final closure assembly](../Edition/P/AdditionalResults/C/ClosureBoundsForTuplesAndIdeals.lean#L89-L134).

### From an obstruction on a fibre power to a single-point separator

The last invocation in the preceding argument is [P.M73481 155–173](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L155-L173), original `v537254`, reading `normalize_with_positions`. Let $F=\overline{\mathbb Q}$, let $k$ be algebraically closed of characteristic zero, and let $K/k$ be the ambient field extension with the compatible $F$-algebra structures in the statement. Write $I(z)$ for the kernel of polynomial evaluation at a tuple $z$ over $F$. For actual parameters $\kappa\in k^\iota$ with coordinates in $\Omega=\mathbb Q(t)$, put

$$
S=\{u\in k^N:A(\kappa,u)=0\text{ for every }A\in T\}.
$$

The equations $T$ and obstruction $P$ have the bounded-coefficient predicate at $\gamma$, and $|\iota|+nN+1\le\gamma$. The separate degree hypothesis on $P$ is $\deg P\le B$. The parameter hypothesis `FrameworkConditions (U 9 γ) (defectIdeal Qbar η)` gives $I(\eta)\subseteq I(\kappa)$ (with $\kappa$ viewed in $K$), and the reverse implication for vanishing of polynomials satisfying the indicated bounded-coefficient predicate. In lines 166–167, the equivalence-extension input extends this bounded agreement of the parameter tuples to the combined parameter and point tuples: there is an array $w\in k^{n\times N}$ whose combined tuple $(\kappa,w)$ agrees with $(\eta,x)$ on vanishing of polynomials satisfying the predicate at $\gamma$.

For a defining equation $A\in T$, the variable injection sends a point index $l$ to $(i,l)$ and leaves parameter indices unchanged. Renaming along this injection preserves the required predicate. The evaluation identity in lines 162–164 identifies the renamed equation on the combined tuple with $A$ on row $i$. Thus every row of $w$ belongs to $S$, while $P(\kappa,w)\ne0$ by the implication from vanishing at $(\kappa,w)$ to vanishing at $(\eta,x)$ (lines 168–169).

It remains to show vanishing of $P(\kappa,y)$ for every array $y$ of rows in $S(\Omega)$. The rational specialization hypothesis alone only treats rows over $\mathbb Q$. The source invokes [P.M73481 76–105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L76-L105) (original `v343061`, reading `embed2`). Its argument works for any characteristic-zero coefficient field algebraic over $\mathbb Q$. In this invocation it is $F$.

For a finite tuple $z$ with coordinates in $\mathbb Q(t)$, represent each coordinate by $p_i(t)/q_i(t)$ with $p_i,q_i\in\mathbb Q[X_t]$ and $q_i(t)\ne0$. If the original representation has zero denominator, the proof replaces it by $0/1$. Algebraic independence of $t$ extends from $\mathbb Q$ to the algebraic coefficient field. The rational-substitution lemma (original `w348245`, lines 61–75) writes the substituted evaluation of any polynomial $Q$ as a quotient $H_Q/D_Q$ with nonzero denominator whenever all the $q_i$ evaluate nontrivially. It constructs this representation by polynomial induction, using common denominators for addition and multiplying numerator and denominator by $p_i,q_i$ for multiplication by a variable.

If $Q(z)=0$, algebraic independence forces the numerator $H_Q$ to be the zero polynomial. Hence every rational substitution of the independent parameters that avoids the denominator zeros produces a rational tuple $r$ with $I(z)\subseteq I(r)$. If $P$ vanishes on all rational tuples with this ideal inclusion, its substituted numerator $H_P$ vanishes at all such substitutions. More precisely, the polynomial $H_P\prod_i \iota_*(q_i)$, where $\iota_*$ extends coefficients from $\mathbb Q$ to $F$, vanishes at every rational assignment. If a denominator is zero, the product is zero. Otherwise the rational vanishing hypothesis applies. The infinite rational grid detects zero polynomials, including in the possibly infinite variable set $t$ since each polynomial depends on finitely many variables. Each denominator polynomial is nonzero, so $H_P=0$. Evaluation at $t$ gives $P(z)=0$. This proves a vanishing implication for the original $P$, so the degree bound is unchanged.

The proof applies this lemma at line 168 to the tuple $z=(\kappa,y)$ and verifies its hypothesis in lines 170–173. A rational tuple with $I(z)\subseteq I(r)$ splits into parameter and point blocks $(v,v')$. Renaming a polynomial in parameter variables alone gives $I(\eta)\subseteq I(v)$, using $I(\eta)\subseteq I(\kappa)$. Renaming the equations of $T$ into each point row shows that every row of $v'$ solves the fibre equations over $v$. These are exactly the two hypotheses of the rational obstruction. It follows that $P(v,v')=0$, and the preceding lemma gives $P(\kappa,y)=0$.

Finally [P.M73481 106–134](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L106-L134) (original `v957260` and `v062926`, reading `indexWeight` and `box_bound_of_separating_polynomial`) removes the point-row multiplicity without increasing the degree. Suppose no polynomial of degree at most $B$ vanishes on $S(\Omega)$ without vanishing on all of $S$. Induct on a finite set $J$ of row indices allowed to range over all of $S$. The other rows stay in $S(\Omega)$. For $J=\varnothing$, vanishing is the result just proved. In the successor step, freeze the parameters and every row except the newly allowed row $j$. Replace that row by the $N$ variables. This gives a polynomial over $k$ of degree at most $\deg P\le B$, since each substituted expression is a constant or a variable. It vanishes on $S(\Omega)$ by the induction hypothesis, so the assumption forces it to vanish on $S$. This proves the successor case. Taking $J$ to be the full index set makes $P$ vanish at the witness array $w$, a contradiction.

The conclusion is therefore precisely a polynomial over $k$ of total degree at most $B$, vanishing on $S(\Omega)$ and nonzero somewhere on $S$. The obstruction uses $nN+|\iota|$ variables. Substituting constants and coordinate variables reduces this to $N$ variables without increasing degree. See the [reading proof](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L66-L139) and [final assembly of this lemma](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L160-L178).

### How to remove the restriction on the coefficient field

Before the recursion, [P.M24442 12–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L12-L37) (original `v879284`, reading `exists_vanishing_polynomial2`) removes a coefficient-field restriction on the separating-polynomial input. Let $t$ be a set of elements of the characteristic-zero field $k$, and let $\Omega=\mathbb Q(t)$ be the subfield they generate over $\mathbb Q$. The input $H$ supplies a separator of degree at most $c$ for a dominated set defined by equations of degree at most $\delta$ whose coefficients lie in $\Omega$. The set $Z$ in the conclusion is only cut out in degree $\delta$ over $k$. The conclusion retains its dominance hypothesis and gives a separator of degree at most $\max(\delta,c)$.

Let $\mathcal S$ be the set of all polynomials over $k$ of degree at most $\delta$ whose coefficients belong to $\Omega$ and which vanish at every point of $Z(\Omega)$. This is the set named `coeffSubalgebra` in the reading module (original `w719710`). Only its description as a set matters. The two cases follow the `by_cases` at original line 18.

* If some $B\in\mathcal S$ is nonzero at a point of $Z$, it is already the required separator. Its degree is at most $\delta\le\max(\delta,c)$ (lines 34–37).
* Otherwise every member of $\mathcal S$ vanishes on all of $Z$. The proof shows that the common zero set of $\mathcal S$ is exactly $Z$ (lines 19–31). The inclusion from $Z$ is this case hypothesis. For the reverse inclusion, take any one of the original defining polynomials $A$ of $Z$ and apply the coefficient decomposition below.

In [P.M36474 8–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M36474.lean#L8-L38) (original `v989340`), the finitely many nonzero coefficients of $A$ span a finite-dimensional $\Omega$-subspace of $k$. Choose a basis $(u_i)_{i<n}$ of this subspace and write the coefficient of each monomial as $\sum_i r_{\alpha i}u_i$ with $r_{\alpha i}\in\Omega$. The polynomials

$$
B_i=\sum_{\alpha\in\operatorname{supp}A}r_{\alpha i}X^\alpha
$$

satisfy $\deg B_i\le\deg A$ and

$$
A=\sum_{i<n}u_i\,\iota_*(B_i),
$$

where $\iota_*:\Omega[X]\to k[X]$ is coefficient extension. The extension $k/\Omega$ can be infinite. Only the span of the coefficients of $A$ needs to be finite-dimensional. The zero polynomial is included by allowing an empty basis. The proof reconstructs $A$ coefficient by coefficient using the basis expansion and the vanishing of coefficients outside its support.

The companion lemma [P.M36474 39–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M36474.lean#L39-L45) (original `w268712`) says that at a point $x\in\Omega^N$,

$$
A(\iota x)=0\quad\Longleftrightarrow\quad
B_i(x)=0\text{ for every }i<n.
$$

Evaluation gives the sum $\sum_i B_i(x)u_i$, and linear independence over $\Omega$ gives the forward direction because $x\in\Omega^N$ implies $B_i(x)\in\Omega$. The converse follows by substitution.

Returning to P.M24442, each $\iota_*(B_i)$ belongs to $\mathcal S$. Its degree is at most $\deg A\le\delta$, its coefficients lie in $\Omega$, and the evaluation lemma applies to every point of $Z(\Omega)$ because $A$ vanishes there. Thus any common zero of $\mathcal S$ annihilates every summand of $A$, hence annihilates $A$. Doing this for every original defining equation proves the reverse inclusion. The same set $Z$ is now presented by $\mathcal S$ with the coefficient restriction required by $H$. Apply $H$ with the original dominance witness, and enlarge its degree bound $c$ to $\max(\delta,c)$ (lines 32–33).

Only the second branch needs to descend the defining equations. In the first branch we already have the separator. See the corresponding [reading proof](../Edition/P/UniformPoints/R/RecursiveNondominatingPointCovers.lean#L18-L43) and [coefficient lemmas](../Edition/P/UniformPoints/I/IndependentCoefficientDecomposition.lean#L13-L50).

### How the recursive cut controls both the number and the degree

The recurrence in project 04, [P.M24442 lines 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L39-L41) (`w732326`, reading name `DegreeBound2`) uses two functions $c_1,c_2$. The first bounds the number and defining degrees of the irreducible pieces in a cover. The second contributes the separator bound $\max(s,c_2(s))$ at input degree $s$. Write $D(n,\delta)=\mathrm{DegreeBound2}(c_1,c_2,n,\delta)$. Then

$$
D(0,\delta)=c_1(\delta),\qquad
B_1=\max(\delta,c_1(\delta)),\quad
B_2=\max(B_1,c_2(B_1)),\quad
B_3=D(n,B_2),
$$
$$
D(n+1,\delta)=B_1(B_3+1)+B_1+B_3.
$$

In the [induction](../Edition/P/UniformPoints/R/RecursiveNondominatingPointCovers.lean#L49-L107)
(original `w545244`, P.M24442 43–101), the invariant is
$N<\operatorname{ht}(I_Z)+n$ for **every nonempty irreducible closed subset** $Z$ of the current set $X$, where $I_Z$ is the vanishing ideal. The induction assumes $N\le\delta$.
At $n=0$ the bound $\operatorname{ht}(I_Z)\le N$ rules out every such $Z$. The cover supplied by the decomposition hypothesis must therefore be empty.

For the successor case, first decompose $X$ into at most $c_1(\delta)\le B_1$ irreducible pieces, each defined in degree at most $B_1$. For a piece $Z$ admitting a dominance witness, choose the separator $P$ of degree at most $B_2$. The cut $Z\cap V(P)$ contains $Z(\Omega)$ and misses a point of $Z$ where $P$ is nonzero. For every nonempty irreducible closed subset $Y$ of this cut,

$$
I_Z\subsetneq I_Y.
$$

The inclusion follows from $Y\subseteq Z$, and $P\in I_Y\setminus I_Z$ witnesses strictness. The height inequality for comparable prime ideals gives $\operatorname{ht}(I_Z)+1\le\operatorname{ht}(I_Y)$, so the successor invariant implies $N<\operatorname{ht}(I_Y)+n$. The original proof therefore invokes the induction hypothesis with input degree $B_2$, and it obtains at most $B_3$ pieces of degree at most $B_3$. To view each resulting piece as closed in $X$, the proof uses its own defining equations and its containment in the original piece. Its nonemptiness and the product criterion for irreducibility are unchanged.

If the piece has no dominance witness, retain it unchanged as a singleton family. Thus either branch gives at most $B_3+1$ pieces, all with defining degrees at most $B_1+B_3$. The union has at most $B_1(B_3+1)$ pieces. Adding the two bounds yields exactly the successor recurrence above. The pieces may overlap.

The next theorem (original `w841360`, reading name `recursive_cover_bound_le`) assumes
$c_1(s)\le \operatorname{ackIterate}(7,100^3,s)$ and
$c_2(s)\le \operatorname{ackIterate}(20,100,s)$.
It bounds $D(n,\delta)$ by
$\operatorname{ackIterate}(20,1000200(n+1),\delta)$.
The final theorem in the module uses $n=s+1$ and $\delta=s$: the initial invariant follows from $N\le s$ and nonnegativity of ideal height. Thus $s+1$ steps suffice for the initial set.

#### The ideal-height and finite-union inputs to the recursion

The induction uses [P.M22744 9–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22744.lean#L9-L31). In w501896 the index set $S$ is finite and $b$ is an extended natural number.
If every $F_i$ has extended cardinality at most $b$ for $i\in S$, the result is
$$
\operatorname{encard}\left(\bigcup_{i\in S}F_i\right)\le\operatorname{encard}(S)b.
$$
The empty-index case is immediate because the union is empty.
For the insert step $i\notin S$, split the union into $F_i$ and the union indexed by $S$.
The extended-cardinality inequality for a union gives an upper bound by the sum of the two bounds:
$$
b+\operatorname{encard}(S)b=(1+\operatorname{encard}(S))b.
$$
The equality of the new index count with $1+\operatorname{encard}(S)$ uses the hypothesis $i\notin S$.
No disjointness of the sets $F_i$ is needed.
In the geometric recursion, the finite index set is the preceding family of irreducible pieces, not the set of points being covered.
Finiteness follows from its finite extended-cardinality bound.
The uniform count $B_3+1$ on each subsequent family thus gives $B_1(B_3+1)$ on their union.

In w861963 the ideal associated to a point set $Z$ is
$$
I(Z)=\bigcap_{z\in Z}\ker(\operatorname{eval}_z:k[X_1,\ldots,X_N]\to k).
$$
The membership lemma w102101 says exactly that $P\in I(Z)$ if and only if $P$ vanishes on every point of $Z$.
The proof of w224796 uses two parts of the irreducible-piece predicate.
Nonemptiness makes $I(Z)$ proper: if it were the whole ring, evaluating $1$ at a point of $Z$ would give $1=0$.
The product test in that predicate gives
$$
AB\in I(Z)\ \Longrightarrow\ A\in I(Z)\ \text{or}\ B\in I(Z).
$$
These are the two clauses of primality.
The proof of w203500 bounds the height of this prime by the Krull dimension of the polynomial ring.
Since the coefficient field has Krull dimension zero, the dimension formula gives
$$
\dim k[X_1,\ldots,X_N]=\dim k+N=N.
$$
This proves $\operatorname{ht}(I(Z))\le N$ in the form needed in the zero-step case.
No assumption of algebraic closure is needed for these ideal lemmas.

The subset lemma w403479 uses the relative closed-set description
$$
Z=\{x\in X:A(x)=0\text{ for every }A\in T\}.
$$
In particular $Z\subseteq X$ is a consequence of the piece predicate, not an extra assumption.
For a piece $Y$ of the cut $Z\cap V(P)$, this gives $Y\subseteq Z$.
Vanishing on $Z$ implies vanishing on $Y$.
The separator belongs to $I(Y)$, whereas its specified nonvanishing point implies $P\notin I(Z)$.
The strict inclusion of prime ideals increases height by at least one.
This supplies the decrease of remaining depth in the recursion.
The degree lemma w281881 enlarges a defining-degree bound using the same defining equations.
It does not replace the zero locus by a different set.
See the [reading auxiliary lemmas](../Edition/P/AdditionalResults/I/IrreducibleComponentCoverInduction.lean#L15-L37).

#### The iterated Ackermann inequalities used to bound the recursion

Write $J(k,j,x)$ for w199358 in [P.M90400 5–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90400.lean#L5-L18), retaining $\operatorname{ack}$ for the Mathlib Ackermann function:
$$
J(k,j,x)=(\operatorname{ack}(k,-))^{[j]}(x).
$$
The square-bracketed exponent denotes function iteration.
The identities w602167 and w237640 are
$$
\begin{aligned}
J(k,j+1,x)&=\operatorname{ack}(k,J(k,j,x)),\\
J(k,j,J(k,j',x))&=J(k,j+j',x).
\end{aligned}
$$
The inequality w027287 follows from $\operatorname{ack}(k,x)>x$, which gives $x\le J(k,j,x)$.
In w235323 the source changes the level, argument and iteration count in separate steps.
Pointwise monotonicity in the level gives $J(k,j,x)\le J(k',j,x)$ for $k\le k'$.
Monotonicity of the iterate in its argument gives $J(k',j,x)\le J(k',j,x')$ for $x\le x'$.
The inflationary property gives $J(k',j,x')\le J(k',j',x')$ for $j\le j'$.
Composition of these inequalities gives the claimed three-variable bound.

The comparison w895310 absorbs the count in one higher Ackermann level:
$$
J(k,j,x)\le\operatorname{ack}(k+1,j+x).
$$
For $j=0$ this is $x\le\operatorname{ack}(k+1,x)$.
For the successor step, monotonicity and the successor identity give
$$
\begin{aligned}
J(k,j+1,x)
&=\operatorname{ack}(k,J(k,j,x))\\
&\le\operatorname{ack}(k,\operatorname{ack}(k+1,j+x))\\
&=\operatorname{ack}(k+1,j+x+1).
\end{aligned}
$$
The last equality is the Ackermann recursion, not a numerical power identity.

In [P.M90400 19–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90400.lean#L19-L35), v847862 gives $2^x\le\operatorname{ack}(3,x)$ from the explicit formula for level three.
The main estimate w641148 is the pair
$$
(x+2)^{x+2}\le\operatorname{ack}(k,x),
\qquad 250\le\operatorname{ack}(k,x)\quad(k\ge6).
$$
First apply w895310 to three iterations of level three.
The inequalities $x+3\le\operatorname{ack}(5,x)$ and $\operatorname{ack}(5,x+1)\le\operatorname{ack}(6,x)$ give
$$
\begin{aligned}
J(3,3,x)&\le\operatorname{ack}(4,x+3)\\
&\le\operatorname{ack}(4,\operatorname{ack}(5,x))\\
&=\operatorname{ack}(5,x+1)\\
&\le\operatorname{ack}(6,x)\\
&\le\operatorname{ack}(k,x).
\end{aligned}
$$
Strict increase in the level and the formula for level two give $2x+4\le\operatorname{ack}(3,x)$.
The inequality $x+2\le2^{x+2}$ then gives
$$
\begin{aligned}
(x+2)^2&\le2^{2x+4}\\
&\le2^{\operatorname{ack}(3,x)}\\
&\le J(3,2,x).
\end{aligned}
$$
A second use of the exponential bound gives
$$
\begin{aligned}
(x+2)^{x+2}&\le(2^{x+2})^{x+2}\\
&=2^{(x+2)^2}\\
&\le2^{J(3,2,x)}\\
&\le J(3,3,x).
\end{aligned}
$$
For the constant bound, $\operatorname{ack}(3,x)\ge4$ implies $J(3,2,x)\ge2^4=16$.
Then $J(3,3,x)\ge2^{16}\ge250$.
Both desired inequalities follow from the bound for $J(3,3,x)$.

The predicate w488775, reading Control, is the abbreviated inequality
$$
\mathcal C(k,j,x;a)\quad\Longleftrightarrow\quad a\le J(k,j,x).
$$
The base argument $x$ remains fixed throughout the arithmetic calculations.
The rule v570375 starts with any $a\le x$.
The rule mono enlarges the index without changing the controlled quantity.
The composition rule v987712 states
$$
\begin{gathered}
\mathcal C(k,j,x;a),\qquad C\le J(k',j',a),\qquad k'\le k\\
\Longrightarrow\mathcal C(k,j'+j,x;C).
\end{gathered}
$$
Indeed
$$
C\le J(k',j',a)\le J(k,j',J(k,j,x))=J(k,j'+j,x).
$$
This applies to a bound evaluated at an intermediate argument $a$, without requiring the function producing $C$ to be monotone.

For the arithmetic rules in [P.M90400 42–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90400.lean#L42-L51), put $z=J(k,j,x)$ with $k\ge6$.
Any constant at most $250$ is controlled at index $j+1$, by w641148.
If $a,b\le z$, then
$$
a^b\le(z+2)^{z+2}\le J(k,j+1,x).
$$
For addition and multiplication it suffices to bound the result by $(z+2)^2$:
$$
a+b\le2z\le(z+2)^2,\qquad ab\le z^2\le(z+2)^2.
$$
The same square bound holds for $a+t$ when $t\le4$.
Because $(z+2)^2\le(z+2)^{z+2}$, all three estimates are controlled at index $j+1$.
These are add, mul and v639272 in the source.
The factorial rule uses $a!\le a^a$ followed by the power rule.
The maximum rule is different: $\max(a,b)\le z$ costs no additional iteration.
To apply a two-operand rule the two input bounds must first be aligned to a common index.

The level-changing rule v480059 in [P.M90400 52–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90400.lean#L52-L53) handles an iteration count that depends on the input.
Suppose $k\ge5$ and
$$
C\le J(k,b,a),\quad \mathcal C(k+1,j,x;a),\quad \mathcal C(k+1,j,x;b).
$$
The comparison w895310 gives $C\le\operatorname{ack}(k+1,b+a)$.
Since $k+1\ge6$, the addition rule bounds $b+a$ by $J(k+1,j+1,x)$.
Monotonicity gives
$$
C\le\operatorname{ack}(k+1,J(k+1,j+1,x))=J(k+1,j+2,x).
$$
The higher level thus absorbs a variable iteration count with two additional iterations.
The final recurrence rule v549216 assumes $f(i+1)\le J(k,j,f(i))$ at every $i$.
Starting from the identity iterate at $f(0)$, composition at the successor step adds $j$ to $ji$.
The resulting conclusion is $f(i)\le J(k,ji,f(0))$; no monotonicity of $f$ is imposed.
See [reading iteration laws and estimates](../Edition/P/UniformPoints/I/IteratedAckermannBounds.lean#L10-L42) and [reading Control rules](../Edition/P/UniformPoints/I/IteratedAckermannBounds.lean#L44-L63).

#### Keeping the recursion's exact iteration budget

We now trace w841360 in [P.M24442 102–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L102-L118), retaining the recurrence notation $D,B_1,B_2,B_3$ above.
The two hypotheses are
$$
c_1(t)\le J(7,100^3,t),\qquad c_2(t)\le J(20,100,t).
$$
The zero-step result follows by raising the first level from $7$ to $20$ and its index from $100^3$ to $1000200$.
For the successor step the first maximum combines $\delta$ with $c_1(\delta)$:
$$
\mathcal C(20,1000000,\delta;B_1).
$$
Apply the second bound at $B_1$, rather than at the original $\delta$.
Composition adds exactly $100$ to the index:
$$
\mathcal C(20,1000100,\delta;c_2(B_1)).
$$
Enlarge the bound on $B_1$ to the same index and take the maximum:
$$
\mathcal C(20,1000100,\delta;B_2).
$$
Apply the induction hypothesis at $B_2$.
Put $L=1000200(n+1)+1000100$.
Composition now gives
$$
\mathcal C(20,L,\delta;B_3).
$$
Enlarge the bound on $B_1$ to index $L$.
Adding one to $B_3$ costs one iteration.
With both operands bounded at $L+1$, multiplication bounds $B_1(B_3+1)$ at $L+2$.
The independent sum $B_1+B_3$ is bounded at $L+1$; enlarge it to $L+2$.
The final addition gives
$$
\mathcal C(20,L+3,\delta;B_1(B_3+1)+(B_1+B_3)).
$$
The exact numerical inequality needed at the end of the induction is
$$
L+3=1000200(n+1)+1000103\le1000200(n+2).
$$
Therefore $D(n,\delta)\le J(20,1000200(n+1),\delta)$.
The proof only uses the two hypotheses at their actual arguments and the composition rule.
In particular, monotonicity of $c_1$ or $c_2$ is not needed.

In w511153, [P.M24442 119–131](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L119-L131), the function is $C(s)=D(s+1,s)$.
Its index at level $20$ is $1000200(s+2)$.
To control this index itself at level $21$, begin with $\mathcal C(21,1,s;250)$.
A product gives $\mathcal C(21,2,s;250^2)$.
Enlarging the first constant's index and multiplying gives $\mathcal C(21,3,s;250^3)$.
Starting with $s$ at index zero, two small additions bound $s+2$ at index two.
Enlarge that bound to index three.
The product gives
$$
\mathcal C(21,4,s;250^3(s+2)).
$$
Since $1000200\le250^3$, the same bound holds for $1000200(s+2)$.
The level-changing rule v480059 now takes $a=s$ and $b=1000200(s+2)$, both controlled at index four.
It gives $\mathcal C(21,6,s;D(s+1,s))$.
Enlarging the index to $100$ yields the precise bound
$$
C(s)\le J(21,100,s).
$$
The geometric recursion applies at depth $s+1$ using $N\le s$ and nonnegative prime ideal height.
Algebraic independence of $t$ supplies the separator over $\mathbb Q(t)$. Once this separator is given, coefficient-field removal works for arbitrary $t$.
Its component input is the first clause of the component-and-linear-image theorem.
The numerical and geometric branches of w511153 thus give different clauses of the same recursive-cover conclusion.
See [reading recursive_cover_bound_le and cast_val_of_dvd](../Edition/P/UniformPoints/R/RecursiveNondominatingPointCovers.lean#L108-L136).

### How the lift and the closure work

Choose an $\Omega$-basis $b_1,\ldots,b_d$ of $K$. The rank hypothesis
gives $d\le\sigma$. Pad each block of $d$ coefficients with zeros. The
linear map $f\colon k^{N\sigma}\to k^N$ sends a coefficient block
$(y_{ij})$ to $x_i=\sum_{j=1}^d y_{ij}b_j$. Every tuple with coordinates in
$K$ is then the image of a tuple of basis coefficients in $\Omega$
(`P.M93769 61–71`), and the cover over $\Omega$ applies to $f^{-1}X$.

For $Z\subseteq k^{N\sigma}$ let $\operatorname{cl}_f Z$ be the Zariski
closure of $f(Z)$. A point belongs to it precisely when every polynomial
that vanishes on $f(Z)$ also vanishes at that point. If $Z$ is an irreducible piece of $f^{-1}X$, this
closure is an irreducible piece of $X$. More is needed for the cover:
a dominance witness on the closure must give one on $Z$, or the
transported cover could contain a piece the $\Omega$ cover excludes
(`P.M93769 29–60`).

The transport is polynomial pullback along $f$. A linear map induces
an algebra map $u$ with $\deg(uP)\le\deg P$ and $(uP)(x)=P(fx)$
(`P.M93769 19–27`). Pulling back the numerators and denominator of a
witness on $\operatorname{cl}_f Z$ preserves each degree bound. To see
why the field condition survives, let $\xi$ be generic for the closure
and $\eta$ generic for $Z$. Then

$$
P(\xi)=0 \quad\Longleftrightarrow\quad (uP)(\eta)=0.
$$

The two evaluations therefore have the same kernel. Lean uses this
to embed a **single residue field** into the two ambient fields.
The ratios of the numerators to the common denominator generate a
subfield there. Its images are the original ratio field and the one
defined by the pulled-back polynomials. Injectivity keeps that second
field larger than $k$, and the general-type transport hypothesis applies
to the isomorphism between the images. Thus a dominance witness on the
closure would give one on $Z$, which the original cover rules out.

Use the pulled-back equations to obtain the cover of $f^{-1}X$ over
$\Omega$, then take the closures of the images. A point of $X$ with coordinates in $K$ lifts through $f$ to
an $\Omega$ point of the inverse image, so it lies in the closure of
its piece. This gives the cover over $K$ (`P.M93769 111–120`). The
second clause of `ComponentAndLinearImageBounds` bounds the equations
of $\operatorname{cl}_f Z$ (`P.M16746 64–65`). At the final assembly
the piece count and this degree bound are named $a$ and $b$, with
$ab+a+b\le B$ (`P.M87477 7–20`). The product below has degree at most
$ab$, each piece degree at most $b$, and there are at most $a$ pieces.

### Finite vanishing patterns and the bounds on their ideals

The fibre-ideal input used by the component construction is assembled
in P.M00476 45–84 from the geometric ideal bounds of P.M42371 104–139.
The following traces the underlying degree-only theorem
[P.M60531 124–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L124-L140), original `v784864`.
Assume that $k$ is algebraically closed of characteristic zero and
that $\sigma$ is finite. The theorem takes two linear-system bounds
as hypotheses. The normal-position estimates used below are proved
in the auxiliary lemmas. The uniform growth comparison in P.M42371
is a subsequent step.

**Degree truncation and coefficient boxes.**
In [P.M97699 10–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97699.lean#L10-L12), put
$$
J_{\le d}=(\{P\in J:\deg P\le d\}).
$$
The containment $J_{\le d}\subseteq J$ always holds.
If $J\subseteq J'$ and $d\le d'$, then $J_{\le d}\subseteq J'_{\le d'}$.
The theorem seeks equality with this ideal, not the assertion
that every member of $J$ has bounded degree.

In [P.M60531 11–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L11-L29), let
$D=\sigma\to\operatorname{Fin}(d+1)$ and define
$$
\Phi_d(c)=\sum_{\mu\in D} c_\mu X^{\operatorname{ex}(\mu)}.
$$
Here the finitely supported exponent $\operatorname{ex}(\mu)$
has value $\mu(i)$ at every $i\in\sigma$.
The exponent map is injective by extensionality.
Consequently the coefficient of $\Phi_d(c)$ at
$\operatorname{ex}(\mu)$ is $c_\mu$, and the coefficient
at an exponent outside the image of this map is zero.
If $\deg f\le d$, then each exponent in its support
has every coordinate at most $d$.
Thus taking $c_\mu=f_{\operatorname{ex}(\mu)}$ reconstructs $f$.
For a general array $c$, the weaker bound
$\deg\Phi_d(c)\le|\sigma|d$ follows by summing exponents.
The source uses this weaker bound on arbitrary arrays
rather than assuming they are supported only in total degree $d$.

Let $W=\Phi_d^{-1}(J)$ be the subspace obtained by taking
the comap of the ideal viewed as a $k$-linear subspace.
If $W$ is contained in the linear span of a set $V$ of arrays,
then every degree-at-most-$d$ member of $J$ is in the ideal
generated by $\Phi_d(V)$.
Indeed its coefficient array belongs to $W$, and applying
the linear map to a linear combination in $W$ yields a
combination of the polynomials with coefficients in $k$.
If $J=J_{\le d}$, this proves the same inclusion for all of $J$.
This is `w710826`.

**Representing intersections by one homogeneous linear system.**
The linear-algebra lemma `w002935` at
[P.M60531 30–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L30-L35) applies to
any subspace $W\subseteq k^\kappa$.
A linear left inverse of its inclusion sends each coordinate
unit vector to an element $g_j\in W$.
Every $c\in W$ is the sum $\sum_j c_j g_j$ because the
left inverse acts as the identity on $W$.
There are $|\kappa|$ such vectors; they need not be independent.

Write $\operatorname{Syz}(k,R,h)$ for the exact predicate
`v268372` of [P.M97699 143–145](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97699.lean#L143-L145).
For a polynomial matrix with at most $R$ variables,
at most $R$ columns and entries of degree at most $R$,
every vector in its kernel belongs to the polynomial-module
span of kernel vectors whose entries have degree at most $h$.
The row index set is not required to have cardinality at most $R$.
The application in P.M42371 109 obtains this predicate
with $h=\operatorname{ack}(6,R)$ from the earlier theorem
[P.M05099 7–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05099.lean#L7-L16), original `w735293`,
under the hypothesis $R\ge65536$.

Suppose an ideal $I$ is characterized by simultaneous
membership in ideals generated by families $g_{ij}$:
$$
f\in I\quad\Longleftrightarrow\quad
\forall i\ \exists(c_{ij})_j,\quad \sum_j c_{ij}g_{ij}=f.
$$
The hypotheses of `w338032`
([P.M60531 36–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L36-L53)) bound the
number of variables, each degree $\deg g_{ij}$, and the
number of columns $|\iota||\kappa|+1$ by $R$.
The matrix used in the proof has rows $i$ and columns
$\operatorname{Option}(\iota\times\kappa)$.
In row $i$ its distinguished entry is $-1$,
its entry in column $(i,j)$ is $g_{ij}$,
and its entries in columns $(i',j)$ with $i'\ne i$ are zero.
The system reads
$$
(My)_i=\sum_j g_{ij}y_{(i,j)}-y_{\mathrm{none}}.
$$
A polynomial $f\in I$ supplies a solution with
$y_{\mathrm{none}}=f$ by choosing the simultaneous coefficients.
Every bounded kernel generator has its distinguished entry
in $I$ by the same membership equivalence.
Since that entry has degree at most $h$, it belongs to
$I_{\le h}$.
Induction on the module span of the bounded kernel generators
shows that the distinguished entry of every solution lies
in $I_{\le h}$: projection to the distinguished entry
respects addition and multiplication by polynomial scalars.
In particular $f\in I_{\le h}$.
The opposite inclusion holds by the definition of truncation,
so $I=I_{\le h}$.

For the intersection theorem `int`
([P.M60531 54–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L54-L63)), take a finite
family $\mathcal Q$ with $q=q_{\le d}$ for every $q\in\mathcal Q$.
Apply the subspace spanning lemma to the coefficient-array
preimage of each $q$, obtaining a family of $|D|$ vectors
in each preimage.
Their polynomial images lie in $q$ and generate $q$ by
`w710826`. Their degrees are at most $|\sigma|d$.
Membership in $\bigcap\mathcal Q$ is membership in every
$q$, hence has the simultaneous representation above.
Use the matrix bound with
$$
|\sigma|\le R,\quad |\sigma|d\le R,\quad
|\mathcal Q|(d+1)^{|\sigma|}+1\le R.
$$
This gives degree generation of the intersection at $h$.
The additional column in the last inequality accounts
for the common polynomial $f$, not another generator of
an individual ideal.

**Uniquely normalized spanning vectors.**
In [P.M60531 64–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L64-L81), the predicate
`w901829` for a subspace $W\subseteq k^\kappa$ is
$c\in W$, $c_i=1$, and $c_j=0$ for all $j\in Z$.
The theorem `v779946` shows that vectors which uniquely
satisfy some such predicate span $W$.
For a nonzero $x\in W$, choose a nonzero vector $y\in W$
whose support is contained in that of $x$ and whose support
has minimal cardinality among such vectors.
Choose $i$ with $y_i\ne0$.
For any $v$ supported on a set containing the support of $y$,
the subtraction
$$
v-v_i y_i^{-1}y
$$
does not introduce support outside that set and cancels its
$i$-th coordinate.
In particular, taking $v=x$ gives a vector in $W$
of strictly smaller support than $x$.
It is in the desired span by strong induction on support
cardinality.

The remaining vector $c=y_i^{-1}y$ is normalized at $i$
and vanishes on the complement of $\operatorname{supp}y$.
If another $c'\in W$ satisfies these conditions,
$c'-c$ belongs to $W$, has support contained in
$\operatorname{supp}y$, and vanishes at $i$.
If $c'\ne c$, it is nonzero with strictly smaller support,
contradicting the minimal choice of $y$.
Therefore $c$ is uniquely normalized for the pair
$(i,(\operatorname{supp}y)^c)$.
The decomposition $x=(x-x_i c)+x_i c$ proves the induction
step, while the zero vector supplies the base case.
This produces spanning vectors characterized by uniqueness,
which is important for the bounded-coefficient argument.
It does not assert a canonical choice of a basis.

**The minimal primes of a finite vanishing pattern.**
In [P.M60531 84–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L84-L101), let $k$ be
algebraically closed, and let $S\subseteq k^\sigma$ be
invariant under agreement on the zero/nonzero tests of a
finite family $\mathcal F$ of polynomials.
Write $I=I_k(S)$ for the full vanishing ideal.
The lemma `v500975` shows that every minimal prime of $I$
is a minimal prime of an ideal generated by a subset of
$\mathcal F$ (written with an additional bottom ideal
in the source).

For every $T\subseteq\mathcal F$, take the minimal primes of
$(T)$. Keep a prime $\mathfrak q$ precisely when $I\subseteq\mathfrak q$.
Write $\mathcal C$ for the finite set of primes retained this way.
Finiteness follows from Noetherianity and the finite powerset.
For $x\in S$, let $T_x=\{f\in\mathcal F:f(x)=0\}$.
The prime evaluation kernel at $x$ contains $(T_x)$.
Choose a minimal prime $q$ over $(T_x)$ contained in
that evaluation kernel.
To show $I\subseteq q$, take $g\in I$ and put
$$
b_x=\prod_{f\in\mathcal F,\ f(x)\ne0}f.
$$
At every point of the zero locus of $(T_x)$, the product
$g b_x$ vanishes: if $b_x$ is nonzero there, the point has
exactly the same vanishing pattern as $x$.
By the invariance hypothesis it belongs to $S$, so $g$
vanishes there.
The Nullstellensatz places $g b_x$ in the radical of
$(T_x)$, which is contained in $q$.
But $b_x(x)\ne0$, so $b_x\notin q$ since $q\subseteq I_k(x)$.
Primality implies $g\in q$.
Thus $q\in\mathcal C$.

If a polynomial belongs to all primes in $\mathcal C$,
the preceding choice for each $x\in S$ places it in
the evaluation kernel at $x$. Hence
$\bigcap\mathcal C\subseteq I$.
Now let $p$ be a minimal prime of $I$.
Since $p$ contains the finite intersection, primality
implies that it contains some $q\in\mathcal C$.
We have $I\subseteq q\subseteq p$ with $q$ prime.
Minimality of $p$ gives $q=p$, proving the assertion.
The full vanishing ideal is used here; no assumption
that $S$ itself is closed is made.

**Normal position and degree bounds for the primes.**
The predicate `w328453` at
[P.M97699 13–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97699.lean#L13-L23)
records a prime $P$, $r$ linear parameter polynomials $y_i$,
and a family $b_j$ of cardinality at most $e$ and degree
at most $e$.
The parameter-polynomial evaluation is injective modulo $P$.
Every polynomial $g$ has a representation
$$
g-\sum_j c_j(y)b_j\in P_{\le e},\qquad
\deg c_j\le\deg g.
$$
For the bottom prime the coordinate variables supply $y$,
and the singleton family $b=1$ gives this predicate at $e=1$.
It can be enlarged to any larger $e$ without changing the data.

In [P.M97699 52–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97699.lean#L52-L70),
set $A=k[Y_1,\ldots,Y_r]$, $B=k[X_\sigma]/P$.
The images of the $y_i$ give an injective map $A\to B$.
The representations modulo $P_{\le e}$ imply that the images
of the $b_j$ span $B$ as an $A$-module, since
$P_{\le e}\subseteq P$.
For multiplication by the image of $g$, represent every
$g b_i$ by this family. The coefficient matrix has entries
of degree at most $\deg g+e$.
The determinant argument in
[P.M75453 40–44, 94–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75453.lean#L40-L103)
gives an annihilating characteristic polynomial of this
matrix, and bounds each coefficient of the minimal polynomial
of the image of $g$ over $A$ by $|\iota|(\deg g+e)$.
This does not require the spanning family to be an $A$-basis.

In the one-polynomial step
[P.M97699 72–112](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97699.lean#L72-L112),
let $f\notin P$, $\deg f\le e$ and $e\ge3$.
The constant coefficient $\nu$ of its minimal polynomial
over $A$ is nonzero, and has degree at most $e(2e)$.
The contraction of each minimal prime over the image of $f$
in $B$ is generated by a prime factor $\pi$ of $\nu$
([P.M75453 71–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75453.lean#L71-L92)).
Indeed the contraction contains $\nu$ and hence a prime
factor. A strict containment above that principal prime
would give, by going down over the integrally closed domain $A$, a chain
of length at least two below the prime of $B$,
contrary to the principal-ideal height bound.
The number of prime factors, counted with multiplicities,
is at most the total degree of $\nu$
(P.M97699 24–36).
For a fixed contracted prime, the finite-module spanning
family bounds the number of primes above it by $|\iota|$,
using the independent residue coefficient vectors of
[P.M75453 46–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75453.lean#L46-L70).
Hence there are at most $e^4$ minimal primes of $(f)+P$.

For each such prime, the hypersurface normalization
[P.M75453 160–185](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75453.lean#L160-L185)
supplies $r-1$ linear parameters modulo $\pi$ and remainders
using powers of the first parameter up to exponent
$\deg\pi-1$. Its division estimate keeps the degrees of
the new coefficients at most the degree of the old
coefficient polynomial.
Compose these new linear parameters with $y$, and replace
the spanning family by $y_0^l b_j$ for $l<\deg\pi$.
Its size and degrees are bounded using $\deg\pi\le2e^2$
and $e(2e^2)+e\le e^4$.
The original representation error and the error divisible
by $\pi(y)$ both belong to the new prime's truncation
at $e^4$. This gives a normal-position presentation with
one fewer parameter. If $r=0$ there can be no nonconstant
prime factor in the zero-variable polynomial ring.
The theorem therefore supplies the required reduction
$r=r'+1$ whenever a new minimal prime exists.

For a family $T$ of degree-at-most-$e$ polynomials,
`v113546` in [P.M97699 113–141](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97699.lean#L113-L141)
uses strong induction on $r$.
If $(T)\subseteq P$, the only minimal prime of $(T)+P$ is $P$.
Otherwise choose $f\in T\setminus P$.
Every minimal prime over $(T)+P$ is minimal over $(T)+Q$
for some minimal prime $Q$ of $(f)+P$ lying inside it.
Apply the induction hypothesis to these $Q$ with budget $e^4$.
Writing the positive initial parameter count as $r+1$, the step
from $r$ to $r+1$ uses the cardinality comparison
$$
e^4(e^4)^{8^r}\le e^{8^{r+1}}.
$$
Thus the minimal-prime count is at most $e^{8^r}$
for an initial presentation with $r$ parameters,
and every resulting prime has a normal-position presentation
with at most $r$ parameters and budget $e^{8^r}$.

**Recovering an ideal from its bounded normal-position data.**
For [P.M97699 147–174](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97699.lean#L147-L174),
assume $\operatorname{Syz}(k,R,h)$, $r\le R$ and
$e(3e)\le R$, and take a normal-position presentation
of $P$ at $e$.
The trace form of the finite fraction-field extension
from P.M97699 37–50 is nondegenerate on $B$.
The proof uses characteristic zero: a nonzero element of
$B$ has a multiple in the image of $A$ which is nonzero,
whose trace is the extension degree times that element.
Its trace on each element of $B$ is the image of a
natural multiple of the negative next coefficient of
its minimal polynomial over the integrally closed ring $A$.

Apply this to $b_i b_j$ in the quotient and form the matrix
$M$ of these trace values over $A$.
The coefficient-degree estimate above and $\deg(b_i b_j)\le2e$
bound all entries by $3e^2\le R$.
For every vector $c$ over $A$, the source proves
$$
Mc=0\quad\Longleftrightarrow\quad
\sum_i c_i(y)b_i\in P.
$$
One direction uses the fact that the $b_j$ span $B$ and
nondegeneracy of the trace; the reverse uses injectivity
of $A$ into its fraction field.
For $g\in P$, take its normal-position representation.
The error is in $P_{\le e}$, so its coefficient vector
belongs to the matrix kernel.
The syzygy bound writes it as a polynomial combination of
kernel vectors with coefficient degree at most $h$.
Each such vector gives an element of $P$ of degree
at most $h+e$, since substitution of the linear parameters
does not increase degree.
The submodule-span induction then places the entire
represented sum in $P_{\le h+e}$.
The error belongs to this ideal too. Hence $P=P_{\le h+e}$.
The trace pairing is used to recover the entire prime,
not just a polynomial vanishing on its zero locus.

**Assembling the finite-pattern theorem.**
Return to [P.M60531 124–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60531.lean#L124-L140).
Let all tests in $\mathcal F$ have degree at most $d$, with
$3\le d$. Choose $e\ge d^{8^{|\sigma|}}$ and
$N\ge2^{|\mathcal F|}e$.
The finite-pattern lemma and the normal-position induction
starting from the bottom ideal give at most $N$ minimal
primes of $I=I_k(S)$.
With the first syzygy bound and $|\sigma|\le R$,
$3e^2\le R$, each such prime is generated in degree $h+e$.

The vanishing ideal is radical: if a power vanishes at
every point of $S$, the polynomial itself vanishes there
because the values lie in a field.
Consequently $I$ is the intersection of its minimal primes
(P.M60531 103–104).
The intersection theorem applied with the second syzygy
bound $\operatorname{Syz}(k,R',h')$ gives $I=I_{\le h'}$,
using the three bounds
$$
|\sigma|\le R',\quad |\sigma|(h+e)\le R',\quad
N(h+e+1)^{|\sigma|}+1\le R'.
$$
The theorem also assumes $h+e\le h'$ and $N(h+e)\le h'$.
The first inequality lets us take $h'$ as a degree bound for
generators of each minimal prime. The second bounds the product below.

For the additional colon witnesses, P.M60531 106–109 gives
$$
gf\in I\quad\Longleftrightarrow\quad
f\in\bigcap_{\substack{q\in\operatorname{Min}(I)\\g\notin q}}q.
$$
This follows directly from the intersection identity
and primality of the minimal primes.
Fix one minimal prime $p$.
For each other minimal prime $q$, select a generator of
degree at most $h+e$ lying in $q$ but not in $p$.
Such a generator exists because otherwise all generators
of $q$ would belong to $p$, contradicting distinctness
and minimality of both primes.
At $q=p$ use the polynomial $1$.
The product $g$ of these selected polynomials lies outside
$p$ by primality and belongs to every other minimal prime.
Its degree is at most $N(h+e)\le h'$.
Therefore the displayed intersection reduces to $p$,
and the colon condition $gf\in I$ is exactly $f\in p$.
For the ideal $I$ itself use $g=1$.
This proves all parts of the degree-only theorem,
including the separator needed in the subsequent
coefficient-bounded generator argument.
Neither the syzygy theorem nor the normal-position
argument is replaced by a bound on the number of tests alone.

See the [reading box and intersection proofs](../Edition/P/SpecialPoints/D/DegreeBoundsForMinimalPrimesOfVarieties.lean#L17-L69),
[normalized vectors and vanishing patterns](../Edition/P/SpecialPoints/D/DegreeBoundsForMinimalPrimesOfVarieties.lean#L70-L108),
[colon witnesses and the assembly](../Edition/P/SpecialPoints/D/DegreeBoundsForMinimalPrimesOfVarieties.lean#L109-L146),
and [normal-position and trace estimates](../Edition/P/SpecialPoints/D/DegreeTruncatedIdealsAndNormalPositions.lean#L16-L180).

### From degree bounds to bounded coefficients in fibre ideals

The degree-only theorem above does not bound the algebraic complexity of the coefficients of its generators.
The continuation in [P.M42371 13–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L13-L139) and [P.M00476 15–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00476.lean#L15-L84) proves a stronger statement for invariant sets and supplies the framework's fibre-ideal and subspace bounds.
In this intermediate argument $A(j,R)$ denotes the $j$-fold iterate of $\operatorname{ack}(6,-)$ (see [P.M31363 8–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31363.lean#L8-L9)).
The initial budget must satisfy $65536\le R$.
The coefficient predicate in the general field argument means having a nonzero integer polynomial certificate of bounded degree and absolute coefficients.
The final statement instead requires exceptional numbers over $\overline{\mathbb Q}$, and uses $U(j,g)$.
These are separate quantitative predicates; the conversion between them is part of the proof.

#### Invariance of polynomial equations and quantified conditions

In [P.M42371 13–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L13-L26), the integer polynomial certifying a field element at budget $R$ also certifies it at every larger budget.
For $n\le R$ and $1\le R$, the polynomial $T-n$ over the integers certifies the natural number $n$ in the field.
The degree is one and all coefficient absolute values are at most $R$.
For a finite family of monomials of degree at most $R$, each with coefficient one, the total degree of the sum is at most $R$.
The coefficient at an exponent counts the members having that exponent.
If the family has at most $R$ members, every such coefficient has the bounded natural-number certificate.
This includes repeated exponents, for which a coefficient need not be one.
The empty family, a single constant monomial and a single variable give the bounded polynomials $0$, $1$ and $X_i$ respectively.

Write $\mathcal D_R(S)$ for the invariant-predicate abbreviation w671894 in P.M42371 11.
The comparison in [P.M31363 44–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31363.lean#L44-L47) tests equality of the evaluations of two polynomials satisfying the degree-and-coefficient predicate at $R$.
A predicate is invariant when agreement on these tests transfers membership from one tuple to the other.
The comparison is symmetric.
In [P.M42371 27–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L27-L35), agreement on the larger set of bounded tests implies agreement at the original smaller budget, giving monotonicity of invariance.
Conjunctions and disjunctions transfer their component predicates.
The rule for an indexed universal family transfers each of its predicates at the same budget.
For an implication $P\Rightarrow Q$, transfer the antecedent from the target tuple back to the original tuple.
Apply the implication there, then transfer the consequent forward.
The reverse transfer of the antecedent uses symmetry of the comparison.
Equality of two evaluated functions is invariant if both functions are given by bounded polynomials.
The two evaluation identities in the hypothesis identify the functions with their corresponding polynomial tests.

In [P.M42371 36–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L36-L43), the coordinate pullback lemma requires an injective map of index types identifying the selected coordinates.
Renaming along this map cannot increase the total degree.
Every nonzero coefficient of the renamed polynomial is an original coefficient, by the coefficient formula for injective renaming.
Every zero coefficient has the bounded zero certificate.
Thus the renamed polynomial satisfies the same size predicate.
The evaluation of that polynomial on the larger tuple is its original evaluation on the selected tuple.
Agreement of the larger tuples therefore transfers agreement of the selected coordinates.
The injectivity condition matters: the proof does not claim that noninjective renaming preserves individual coefficients.
All subsequent coordinate selections and permutations must satisfy this condition.

Quantification uses the stronger equivalence-extension theorem, rather than just the Boolean rules.
In [P.M42371 44–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L44-L48), each of the parameter tuple and the quantified tuple must have at most $R$ coordinates.
For an existential assertion, extend the bounded agreement of the two parameter tuples to agreement of the full tuples, including a chosen witness.
The extension theorem supplies the new witness and agreement at $R$ when the parameters agree at $A(1,R)$.
The original invariant predicate then transfers to the new witness.
For universal quantification, choose an arbitrary value of the quantified tuple at the target.
Use the same extension theorem backwards to construct a tuple at the source.
Apply the source universal assertion and transfer its predicate to the target using symmetry.
Thus each tuple quantifier costs an application of $A(1,-)$.
The coordinate dimensions of products add, and the dimension of $F^\sigma$ is $|\sigma|$ (lines 49–50).
The unit type contributes no coordinates.

The coordinate equality tests in lines 52–56 follow from bounded evaluation equality using one variable for the chosen coordinate.
In particular the equality of corresponding coordinates in two coefficient tuples is invariant whenever $1\le R$.
For the next construction put $D=\sigma\to\operatorname{Fin}(d+1)$ and write $P_c$ for the box polynomial associated to a tuple $c:D\to F$.
The polynomial $P_c$ itself need not have bounded coefficients as $c$ varies.
The zero-test lemma [P.M42371 57–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L57-L68) instead uses a universal polynomial in the coefficient and point variables:
$$
Q(C,X)=\sum_{\mu\in D} C_\mu X^{\operatorname{ex}(\mu)}.
$$
Each term has degree at most $1+|\sigma|d$.
There are $|D|$ terms.
The monomial-sum bound applies when these two quantities are at most $R$.
The evaluation calculation splits the exponent into the coefficient coordinate of exponent one and the point coordinates, and expands the finite sum.
It gives $Q(c,x)=P_c(x)$.
Therefore $P_c(x)=0$ is an invariant test on the combined tuple $(c,x)$.
This is how arbitrary coefficient tuples can occur in the quantified argument.

#### Normalized generators of colon spaces

The lemma small in [P.M42371 69–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L69-L102) works over an algebraically closed field $F$.
Assume the equivalence-extension and bounded-fibre-witness inputs for equality comparison.
Let $S(a,x)$ be invariant at budget $R$ and fix the parameter $a$.
Let $I_a$ be the vanishing ideal of its fibre.
Given a coefficient tuple $g:D\to F$, the relevant coefficient space is
$$
W_g=\{v:P_gP_v\in I_a\}.
$$
The source assumes that the given set of coefficient tuples $U$ equals this space, expressed by the equivalence e.
It also assumes a uniquely normalized vector $v$ with membership in $U$, coordinate $v_i=1$, and $v_j=0$ for every $j\in Z$.
The normalization coordinates $i,Z$ are fixed throughout the lemma.
Besides $65536\le R$, the size assumptions are $|\sigma|\le R$, $|\iota_\alpha|+2|D|\le R$ and $1+|\sigma|d\le R$.
Here $\iota_\alpha$ indexes the coordinates in the chosen equivalence $\alpha \simeq (\iota_\alpha \to F)$ from [P.M31363 20–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31363.lean#L20-L23).

The proof first encodes normalized membership in $W_g$ using the equivalence
$$
P_gP_v\in I_a
\quad\Longleftrightarrow\quad
\forall x,\ S(a,x)\Rightarrow
(P_g(x)=0\ \lor\ P_v(x)=0).
$$
Evaluation of a product is the product of evaluations; the zero-product equivalence uses the field structure.
Pull back the fibre predicate and each of the two universal polynomial tests to the full tuple $(a,g,v,x)$.
The three coordinate inclusions select the appropriate blocks and are injective.
The implication and disjunction rules preserve invariance at $R$.
Universal quantification in $x$ increases the budget to $A(1,R)$.
The dimension conditions needed for this use of equivalence extension follow from the hypotheses of small.
The equations $v_i=1$ and $v_j=0$ are then imposed at the increased budget.
The indexed universal-family rule imposes all the zero-coordinate conditions without another tuple quantifier.
This produces the predicate h1 in P.M42371 80–87.

Next express the uniqueness of a normalized vector with fixed $(a,g)$.
Conjoin h1 with the assertion that every coefficient tuple satisfying h1 equals $v$.
Equality of these tuples is expressed by equality of each coordinate, using the earlier coordinate tests.
The pullback selects the alternative coefficient tuple while leaving $(a,g)$ fixed.
Universal quantification over that alternative tuple costs one more increase in budget.
Monotonicity allows the original h1 assertion at the new budget as well.
The resulting h2 is invariant at $A(1,A(1,R))=A(2,R)$.
It encodes normalized membership and uniqueness together.

Now existentially quantify the coefficient tuple $g$.
The coordinate permutation places $(a,v)$ in the parameter block and $g$ in the quantified block.
Because this permutation is injective, the preceding coordinate pullback rule applies.
The existential rule raises the budget to $A(3,R)$.
The resulting predicate h3 asks whether there exists a coefficient tuple for which $v$ is uniquely normalized in the associated colon space.
The given $g$ provides a witness that h3 holds for $v$.
In particular the coefficient tuple $g$ is no longer a fixed parameter of h3.

The next step proves that the fibre of h3 at $a$ is countable.
For every possible $g$, the colon identity of P.M60531 106–109 identifies $W_g$ with the inverse image under the box polynomial map of
$$
\bigcap_{\substack{p\in\operatorname{Min}(I_a)\\P_g\notin p}}p.
$$
The set of minimal primes is finite by Noetherianity.
The selected subfamilies therefore lie in the finite family of subsets of the minimal-prime set.
For each such subset, consider the normalized vectors in the corresponding inverse-image space which are unique with the given normalization.
That set is subsingleton: any two elements satisfy the same normalization, and either uniqueness assertion gives equality.
The union of these subsingleton sets over the finite family is countable.
Every vector satisfying h3 lies in that union by choosing the subfamily selected by its witness.
Countability allows us to use the second clause of the bounded-fibre-witness theorem in [P.M24435 43–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24435.lean#L43-L44).
The second clause bounds the actual given vector, whereas the first would only supply some bounded witness.
Its budget becomes $A(2,A(3,R))=A(5,R)$.
The conclusion w816339 is the relative-coordinate predicate of [P.M31363 50–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31363.lean#L50-L52).
For every coordinate of $v$ it supplies a bounded polynomial on the parameter coordinates and one additional coordinate, vanishing at that value but not identically zero after specializing the parameter.
For each $v$ and each coordinate, the certificate uses only $a$ as parameters. The polynomial may depend on $v$ and on the coordinate.

#### Applying the degree theorem with its two distinct syzygy budgets

The assembly [P.M42371 103–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42371.lean#L103-L139) takes a finite family $\mathcal F$ of at most $R$ polynomials, each of degree at most $R$.
Membership in $S\subseteq F^\sigma$ is determined by the zero/nonzero tests of this family.
Assume $F$ algebraically closed of characteristic zero, $|\sigma|\le R$ and $65536\le R$.
For $I=I(S)$, it gives the count of minimal primes and degree generation of $I$ and each minimal prime at $A(4,R)$.
With the additional invariance, equivalence-extension and bounded-fibre hypotheses, it also gives generation using degree-$A(8,R)$ polynomials whose coefficients are zero or bounded roots.
These stronger hypotheses are not needed for the degree-only conclusion.

In line 109 the syzygy input is obtained uniformly at every budget $x\ge R$ using w735293 of [P.M05099 14–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05099.lean#L14-L15), stated in [P.M24435 61–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24435.lean#L61-L64).
That result gives the homogeneous syzygy-generator degree bound $\operatorname{ack}(6,x)$.
Its inhomogeneous conclusion is not needed here.
For the finite-pattern theorem of P.M60531 124–140, the source makes the exact assignments
$$
\begin{aligned}
d&=R, & e&=E(2,R), & N&=E(6,Y),\\
Y&=\operatorname{ack}(6,E(5,R)),&
B&=\operatorname{ack}(6,E(8,Y)).
\end{aligned}
$$
Here $E$ is the tower function used in the source.
The first syzygy budget is $E(5,R)$ with degree bound $Y$.
The second is $E(8,Y)$ with degree bound $B$.
Both are admissible because they are at least $R$.
The proof records $R\le Y$, $R\le B$, $E(2,R)\le Y$ and $Y+E(2,R)\le E(1,Y)$ before applying the finite-pattern theorem.
The initial degree $R$ is at least three.

The individual inequalities in P.M42371 120–123 supply the remaining hypotheses of that theorem.
The first power estimate bounds $R^{8^{|\sigma|}}$ by $e$.
The number of patterns times the component bound, $2^{|\mathcal F|}e$, is at most $N$.
The first matrix budget admits both $|\sigma|$ and $e(e+e+e)$.
The second admits $|\sigma|$, $|\sigma|(Y+e)$ and $N(Y+e+1)^{|\sigma|}+1$.
The tower estimates also bound $Y+e$ and $N(Y+e)$ by $B$.
Thus the previously proved theorem applies with two different linear-system bounds.
It yields at most $N$ minimal primes, generation of every relevant $q$ in degree $B$, and a separator $g$ of degree at most $B$ satisfying $gf\in I\iff f\in q$.

The comparison at lines 124–126 establishes $E(4,B)\le A(3,R)$.
After substituting the definition of $B$, the tower-versus-Ackermann comparison w671346 at index four bounds its tower extension.
Monotonicity of $\operatorname{ack}(6,-)$ and the addition inequality control the enlarged argument.
Substitute the definition of $Y$ and apply the analogous comparison at index nine.
The final comparison w435526 uses the admissible lower bound on $R$.
These inequalities combine to give the three iterates in $A(3,R)$.
The source then enlarges to $B\le A(4,R)$.
The count estimate follows since $N=E(6,Y)\le E(8,Y)\le B$.
The degree-generation equality at $A(4,R)$ follows by monotonicity of truncation and its containment in the original ideal.

For the conditional coefficient assertion, the ideal-span comparison and the normalized-vector spanning theorem reduce generation of $q$ to its uniquely normalized box coefficient tuples.
The box uses $d=B$, and a separator polynomial $g$ of degree at most $B$ is reconstructed from its coefficients in this same box.
The colon identity for $g$ gives precisely the space equality required by small.
Every chosen normalized generator has the required uniqueness.
The box dimension is $(B+1)^{|\sigma|}\le E(2,B)$.
The two box dimensions together, including the zero-dimensional unit parameter, and the degree requirement $1+|\sigma|B$ are at most $E(4,B)$.
By the previous comparison, $A(3,R)$ admits all these budgets.
The original invariance assumption is increased to this budget before applying small.
Its result has budget $A(5,A(3,R))=A(8,R)$.
The unit parameter supplies no coordinates, so the relative-coordinate witness is exactly the bounded-root predicate w254209 in P.M42371 103.
The degree of each box polynomial is at most $|\sigma|B$, also admitted by $A(8,R)$.
Every exponent either comes from the box, with its coefficient equal to an entry of the bounded vector, or has coefficient zero.
This proves the coefficient-bounded ideal-span inclusion.
It does not require that the original polynomials in $\mathcal F$ have bounded coefficients.

#### Descending a bounded root to an exceptional number

In [P.M00476 15–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00476.lean#L15-L24), put $F=\overline{\mathbb Q}$ and let $K$ be an $F$-field.
The lemma lift takes a polynomial $f$ over $K$ of degree at most $g$ with every coefficient the image of an exceptional element of $F$ at $g$.
Choose one such preimage for every exponent.
Sum the monomials of the support of $f$ using those coefficients to construct a polynomial $P$ over $F$.
Mapping coefficients to $K$ recovers the support expansion of $f$.
Injectivity of the coefficient map preserves support, hence total degree.
The same injectivity identifies every coefficient of $P$ with its chosen preimage, including coefficients outside the support.
Thus $P$ has the bounded polynomial predicate at $g$ and maps to $f$.
This argument uses actual scalar preimages, not a coefficient-linear-functional descent.

For [P.M00476 25–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00476.lean#L25-L42), assume $K$ algebraically closed and that $x$ has a bounded-root witness at $g$.
The witness polynomial vanishes at $((),x)$ and has some nonzero evaluation at $((),t)$.
The additional-consequences input converts each general field coefficient certificate to a preimage over $F$ exceptional at $g+2$.
Both the degree and these coefficient bounds fit within $U(1,g)$.
Apply lift at this budget.
The original coordinate type is $\operatorname{Empty}\sqcup\operatorname{Unit}$ and can be renamed injectively to $\operatorname{Unit}$.
The evaluation identity in lines 30–31 identifies evaluation of the renamed polynomial after scalar extension with the original evaluation.
The renamed polynomial cannot be zero because the witness had a nonzero evaluation.
If $x$ were transcendental over $F$, the singleton tuple with entry $x$ would have injective polynomial evaluation.
That contradicts the nonzero polynomial vanishing at $x$.
Thus $x$ is algebraic over $F$.
Since $F$ is algebraically closed, the irreducible minimal polynomial of $x$ has degree one, giving a preimage $c\in F$.
Injectivity of the algebra map transfers the vanishing relation to this $c$.
The injective-renaming bound controls the polynomial size at $U(1,g)$.
The polynomial closure input applied to the singleton tuple gives the exceptional-number bound at $U(1,U(1,g))=U(2,g)$.
This is the quantitative conclusion of v485831; algebraicity by itself would not give the required size certificate.

#### The fibre bounds and the bounded subspace generators

The framework statement is w955294 in [P.M89610 44–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L44-L47), proved by w012859 in [P.M00476 45–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00476.lean#L45-L84).
Let $K$ be an algebraically closed $F$-field, and let the parameter and point types satisfy $|\kappa|+|\sigma|\le g$.
The first assertion assumes $K$ uncountable and an invariant set $S$ of combined tuples.
Fix $a:\kappa\to K$ and write $S_a=\{x:(a,x)\in S\}$.
The field embedding from $F$ supplies characteristic zero of $K$.
The polynomial closure theorem gives a finite set of all bounded $F$-polynomials in the combined coordinates, of cardinality at most $U(1,g)$.
For each such polynomial define $\phi(P)$ over $K$ by extending coefficients and substituting constants $a_i$ for parameter coordinates and variables for point coordinates.
Both types of substitutions have degree at most one.
The total-degree substitution estimate and support inclusion for the coefficient map give $\deg\phi(P)\le\deg P$.
The composition rule for evaluation gives $\phi(P)(x)=P(a,x)$.
In the proof this is checked on the two kinds of coordinate variables.
The image family of polynomials under $\phi$ is finite, with cardinality no larger than the original family.
Its members have degree at most $g$, even though their coefficients need not satisfy the original exceptional-number predicate.
Agreement of two points on the image-family zero tests implies agreement of the combined tuples on all bounded original zero tests.
Therefore membership in $S_a$ transfers by the assumed invariance of $S$.

Apply the geometric theorem at $R=U(2,g)$.
This admits the point dimension, the degrees and the cardinality of the specialized family, and satisfies $65536\le R$.
The first conclusions give the count and degree bounds at $A(4,U(2,g))$.
The framework comparison coreA_le_U and monotonicity bound this quantity by $U(9,g)$.
This proves the count of minimal primes and the degree generation of the fibre vanishing ideal and each of its minimal primes.
There is no coefficient bound required after this parameter specialization.

For the stronger coefficient conclusion, the source explicitly assumes that $\kappa$ is empty.
Only in this case the coordinate injection at lines 79–84 identifies the combined tuple with the point tuple in the unit-parameter formulation.
Cases involving a left-summand index are discharged by emptiness of $\kappa$.
The right-summand index map is injective by equality of the corresponding point indices.
The evaluation identity for this map recovers the combined tuple.
The additional-consequences input turns the original bounded vanishing-test invariance into the general equality-comparison invariance.
The coordinate pullback supplies the unit-parameter invariant predicate required by the coefficient theorem.
Its equivalence-extension and bounded-fibre-witness inputs come from the additional-consequences theorem, using uncountability for the witness theorem.

This gives generators of degree at most $A(8,U(2,g))$ whose coefficients are either zero or bounded roots.
The growth comparison bounds that budget by $U(10,g)$.
For each bounded-root coefficient, v485831 gives a preimage in $F$ exceptional at the twice-increased budget.
Composition monotonicity places the resulting bound within $U(15,g)$.
For zero coefficients use the exceptional number zero at the same final budget.
The total-degree bound also lies within $U(15,g)$.
The polynomial lift lemma supplies a bounded $F$-polynomial whose coefficient extension is the given generator.
Thus $q$ lies in the span of those members of $q$ which are images of bounded polynomials over $F$.
The reverse inclusion is immediate from membership of each generator in $q$.
This proves the conditional equality at $U(15,g)$, without asserting it for nonempty parameter types.

The second assertion of the framework is about a subspace $V\subseteq F^\sigma$ invariant under bounded vanishing tests.
The proof handles this assertion first, at lines 47–55.
Use the uniquely normalized vector spanning theorem and take such a vector $c\in V$, with specified coordinate $c_i=1$ and prescribed zero coordinates.
The bounded-representative clause of the equivalence-extension input at $U(1,g)$ gives $c'$ with exceptional entries at $U(9,U(1,g))$ and agreement of bounded tests.
The monotonicity of agreement transfers membership to $c'\in V$.
Testing the coordinate variables proves $c_j=0\iff c'_j=0$ for every $j$.
In particular $c'_i\ne0$.
The vector $(c'_i)^{-1}c'$ remains in $V$, has coordinate $i$ equal to one and satisfies every prescribed zero condition.
Uniqueness of the normalized vector gives $c=(c'_i)^{-1}c'$.
The growth comparison enlarges the entry bound of $c'$ to $U(15,g)$.
Hence $c$ belongs to the span of vectors in $V$ whose coordinates are exceptional at $U(15,g)$.
The proof does not bound the scalar $(c'_i)^{-1}$ or the entries of the normalized vector itself.
The normalized spanning theorem gives the desired inclusion of all of $V$ in this span.
The reverse inclusion follows from the subspace property.

In the framework assembly [P.M69090 35–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69090.lean#L35-L41), line 39 uses w012859 with the previously proved additional consequences, equivalence extension and polynomial closure.
The bound $U(9,g)$ controls the number of minimal primes and the degrees of generators for the fibre ideal and for each of its minimal primes.
When $\kappa$ is empty, the scalar-extended generators for both the ideal and its minimal primes also admit the coefficient bound $U(15,g)$.
The same $U(15,g)$ bounds spanning vectors of invariant subspaces.
The subsequent component-cover argument uses the count and degree generation, rather than the stronger coefficient conclusion.

See the [reading invariance rules](../Edition/P/SpecialPoints/F/FieldDefinabilityAndMinimalPrimes.lean#L17-L74),
[normalized colon-space witness](../Edition/P/SpecialPoints/F/FieldDefinabilityAndMinimalPrimes.lean#L75-L108),
[degree and coefficient bounds](../Edition/P/SpecialPoints/F/FieldDefinabilityAndMinimalPrimes.lean#L109-L145),
[exceptional coefficient lift](../Edition/P/AdditionalResults/F/FiberIdealsAndSubspaceGenerators.lean#L21-L48),
and [fibre and subspace assembly](../Edition/P/AdditionalResults/F/FiberIdealsAndSubspaceGenerators.lean#L51-L90).

### Bounding irreducible components via universal equations

The component bound used in the recursive cover is obtained in [P.M69354 13–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L13-L92). Work over an uncountable algebraically closed field $k$ of characteristic zero and assume $N\le\sigma$. Let $X\subseteq k^N$ be cut out by a family $T$ of polynomials of total degree at most $\sigma$. `exists_bounded_irreducible_cover` (original `w534536`) expresses $X$ as a finite union of nonempty irreducible closed subsets, with both the number of subsets and their defining degree bounded by $U(9,b(\sigma))$, where

$$
b(\sigma)=(\sigma+1)^\sigma(\sigma+1)^\sigma+\sigma^2+\sigma+1.
$$

The degree bound controls the degrees of the equations defining each subset.

**Passing to universal equations (lines 13–38 and 69–84).** The finite-family lemma [P.M61875 32–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61875.lean#L32-L46), original `w312980`, takes a basis of the $k$-linear span of $T$ consisting of members of $T$. Each monomial of a member of $T$ lies in the exponent box $W=\operatorname{Fin}(N)\to\operatorname{Fin}(\sigma+1)$ because every exponent is at most the total degree. The monomials indexed by this box span a space of dimension at most $(\sigma+1)^N$. Thus one can select $g_i\in T$ for $i\in\operatorname{Fin}(n)$ with $n\le(\sigma+1)^N$, such that vanishing of all the $g_i$ at any point implies vanishing of every member of $T$. This also applies to an empty defining family.

Write $g_i(x)=\sum_{w\in W}a_{i,w}\prod_j x_j^{w_j}$, as in `v010477`. The universal polynomial `universalPolynomial` (original `w317477`) over $\mathbb Z$ in the coefficient and point variables is

$$
P_i(A,x)=\sum_{w\in W} A_{i,w}\prod_j x_j^{w_j}.
$$

The source constructs it first as a sum of monomials, then proves the displayed formula (`w546453`). Each term has degree at most $1+N\sigma$, which also bounds the total degree. The absolute value of each integer coefficient is at most $|W|=(\sigma+1)^N$ (`w731898`, `w075628`). After embedding $\overline{\mathbb Q}$ in $k$ and extending the integer coefficients to $\overline{\mathbb Q}$, these estimates imply the bounded polynomial predicate `productCoeff` at budget $b(\sigma)$. The coefficient variables number $n(\sigma+1)^N$. Together with the $N$ point variables they fit within the same budget. In particular, the actual coefficients $a_{i,w}$ need not satisfy any arithmetic height bound.

**The fibre and its minimal primes (lines 85–92).** Let $S$ be the set in the combined parameter and point space defined by the universal equations. The bounded-relation invariance condition for $S$ follows from the bounded polynomial predicate for each $P_i$. Agreement on vanishing of bounded polynomials implies that membership in $S$ transfers. Specialize the coefficient block to the chosen $a=(a_{i,w})$. The evaluation identity $P_i(a,x)=g_i(x)$, together with the finite-family lemma, identifies the fibre with $X$ in both directions. The imported fibre-ideal bound `w955294` (reading `fiberIdealAndSubspaceBounds`) now gives, for $I=I_k(X)$,

$$
\#\operatorname{Min}(I)\le U(9,b(\sigma)),
\qquad
q=\langle P\in q:\deg P\le U(9,b(\sigma))\rangle
\quad(q\in\operatorname{Min}(I)).
$$

Only the minimal-prime count and the degree-generation conclusion of the fibre-ideal bound are used here. The final step is the separate lemma `comp` (P.M69354 40–54).

Indeed, for any natural bound $B$ satisfying these two ideal estimates, take the zero loci $V_k(q)$ of all minimal primes of $I$. Each lies in $X$ because $q$ contains the original defining equations. Conversely, for any $x\in X$, the vanishing ideal of the singleton $\{x\}$ is prime and contains $I$. A minimal prime of $I$ contained in that prime gives a member of the cover containing $x$. The polynomial ring is Noetherian, so $I$ has only finitely many minimal primes. Their set yields a cover of extended cardinality at most $B$. The Nullstellensatz identifies the vanishing ideal of each $V_k(q)$ with $q$. Properness of $q$ ensures nonemptiness and primality gives the product test for irreducibility. Finally, the generation hypothesis for $q$ identifies its zero locus with the zero locus of its elements of degree at most $B$. This proves the claimed cover with bounded defining degree using only the generation bounds on the minimal primes of $I$.

**Growth of the bound (lines 56–65).** The source compares $A(3,y)$ with $\operatorname{ackIterate}(7,21,y)$ in `v865427`, then iterates this estimate to obtain $U(i,g)\le\operatorname{ackIterate}(7,21i,g)$ in `w847157`. The indexed growth calculation in `w813017` bounds $U(9,b(\sigma))$ by $E(100^2,\sigma)$, where $E$ denotes the level-seven iterated Ackermann bound used in that section. The later assembly uses the larger common bound for both components and image closures. See the [reading universal equations and component lemma](../Edition/P/UniformPoints/E/EffectiveIrreducibleComponentCovers.lean#L18-L59) and the [reading growth and fibre argument](../Edition/P/UniformPoints/E/EffectiveIrreducibleComponentCovers.lean#L61-L97).

### Why the closure of an image has bounded defining degree

The separate component-and-image input in P.M16746 64–65 is proved in [P.M96057 55–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96057.lean#L55-L61) (original `w924562`, reading `decomposition_projection_bounds`). The coordinate-projection step in [lines 17–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96057.lean#L17-L54) (original `w314679`) takes place over an uncountable algebraically closed field of characteristic zero. Suppose $N,M\le\sigma$, $0<\sigma$, and $X\subseteq k^N$ is cut out in degree at most $\sigma$. For any coordinate map $\pi:\operatorname{Fin}(M)\to\operatorname{Fin}(N)$, it bounds the equations of the Zariski closure of the image under $x\mapsto x\circ\pi$. There is no injectivity hypothesis on $\pi$.

As in the component bound [P.M69354 67–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L67-L94), choose a finite defining subfamily of size $n\le(\sigma+1)^N$. The universal polynomials have variables indexed by a coefficient set of size $n(\sigma+1)^N$ and by the $N$ source coordinates. Put

$$
b(\sigma)=(\sigma+1)^{2\sigma}+\sigma^2+\sigma+1.
$$

This is the budget of P.M69354 56 (original `v115716`). The coefficient variables together with the $M$ target variables, $N$ source variables and one extra slot fit within $b(\sigma)$ (P.M96057 37–40). The universal equations satisfy the bounded-degree-and-coefficient predicate at that budget.

The source now uses the set of parameter/target tuples $(a,y)$ for which there exists a source tuple $z$ satisfying the universal equations at coefficients $a$ and the equations $z_{\pi(j)}=y_j$ for all $j$. It must show that this existential condition transfers between tuples with equivalent bounded polynomial relations. The equivalence-extension input (line 43) supplies the new witness $z'$ and the equivalence on the enlarged tuples. The universal equations transfer by reindexing the bounded polynomials. The coordinate equations transfer using $X_i-X_j$, whose bounded-coefficient property was proved at lines 8–16. In particular this argument works even when two target coordinates refer to the same source coordinate.

At the actual coefficients of the chosen defining equations, the fibre of this existential set is exactly the image of $X$ (lines 48–51). The fibre-ideal input gives bounded generators of its vanishing ideal. Taking zero loci, as in lines 52–54, shows that its **closure** is cut out in degree at most $U(9,U(9,b(\sigma)))$. The defining equations may be taken to be the polynomials in that vanishing ideal with total degree at most this bound.

Finally, the assembly at lines 55–61 uses the common parameter $2s+1$ and chooses

$$
D(s)=U(9,U(9,b(2s+1))).
$$

The indexed growth estimate in line 56, using the bounds of P.M69354 59–66, gives $D(s)\le\operatorname{ackIterate}(7,100^3,s)$. The common-field-extension input supplies an uncountable algebraically closed extension of $k$. This extension also has characteristic zero. The first branch invokes the irreducible-cover descent lemma with the component bound, enlarging its smaller budget to $D(s)$. The second invokes the linear-image descent lemma `proj` with the coordinate-projection bound above. Thus both outputs of `ComponentAndLinearImageBounds` have the same bound, including the closure of an arbitrary linear image over the original field $k$. The final result holds over any algebraically closed field $k$ of characteristic zero, even when $k$ is countable.

See the [reading projection proof](../Edition/P/UniformPoints/D/DecompositionAndProjectionBounds.lean#L14-L60) and its [assembly](../Edition/P/UniformPoints/D/DecompositionAndProjectionBounds.lean#L61-L67).

#### The exact level-seven bound on components and images

The imported hierarchy $A$ is not Mathlib's Ackermann function.
The separate comparison in [P.M05921 12–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05921.lean#L12-L46) starts from the iteration comparison w844177 and the exponential comparison v224196.
For the tower function $S(k,x)$ (original w456828.w731930) the recursion is
$$
S(0,x)=x,\qquad S(k+1,x)=2^{S(k,x)}.
$$
Induction gives $S(k,x)\le J(3,k,x)$.
At the successor step the exponential comparison bounds $2^{S(k,x)}$ by $\operatorname{ack}(3,S(k,x))$.
The induction hypothesis and monotonicity in the argument bound the latter by $J(3,k+1,x)$.

The estimate v957874 proves for all $k$ the auxiliary inequality
$$
2^k(x+1)\le J(3,k,x)+1.
$$
At $k=0$ both sides are $x+1$.
The level-two formula $\operatorname{ack}(2,u)=2u+3$ and monotonicity in the level imply
$$
\operatorname{ack}(3,u)+1\ge2(u+1).
$$
Applying this to $u=J(3,k,x)$ and multiplying the induction hypothesis by two proves the successor case.
At $k=20$ the coefficient $2^{20}$ is larger than $70000$, so lowering that coefficient absorbs the extra $1$ on the right, even at $x=0$.
Thus
$$
70000x+70000\le J(3,20,x).
$$

The hierarchy comparison v044035 is
$$
A(j,x)\le\operatorname{ack}(j+4,70000x+70000).
$$
At $j=0$, the source unfolds $A(0,x)=T(99,x)=S(99,x+65536)$.
The tower and one-level iteration comparisons give
$$
S(99,x+65536)\le J(3,99,x+65536)\le\operatorname{ack}(4,99+x+65536).
$$
The last argument is at most $70000x+70000$, proving the base case.
For the successor step use the induction hypothesis at a variable $y$.
The affine bound above and the increase of level from three to $j+4$ give
$$
70000y+70000\le J(j+4,20,y).
$$
Consequently
$$
A(j,y)\le\operatorname{ack}(j+4,J(j+4,20,y))=J(j+4,21,y).
$$
The hierarchy recursion is $A(j+1,x)=(A(j,-))^{[x+99]}(x)$.
The proof uses the previously established monotonicity of $A(j,-)$ to compare its iterates with iterates of $J(j+4,21,-)$.
The latter is already a twenty-one-fold iterate, so repeating it $x+99$ times gives a single iterate with count $21(x+99)$.
The comparison then yields
$$
\begin{aligned}
A(j+1,x)&\le J(j+4,21(x+99),x)\\
&\le\operatorname{ack}(j+5,21(x+99)+x)\\
&\le\operatorname{ack}(j+5,70000x+70000).
\end{aligned}
$$
The final step compares the natural-number arguments.
See [reading hierarchy comparison](../Edition/P/AdditionalResults/A/AckermannBoundsForGrowthHierarchy.lean#L17-L50) and [reading tower definition](../Edition/P/AdditionalResults/P/PowerTowerBoundCalculus.lean#L88-L91).

In [P.M69354 57–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L57-L65), v865427 applies the hierarchy comparison at $j=3$.
Use the affine bound again, raising the level from three to seven:
$$
\begin{aligned}
A(3,y)&\le\operatorname{ack}(7,70000y+70000)\\
&\le\operatorname{ack}(7,J(7,20,y))\\
&=J(7,21,y).
\end{aligned}
$$
The uniform bound $U(i,g)$ is $(A(3,-))^{[i]}(g)$.
The recurrence rule v549216 at budget $21$ therefore gives w847157:
$$
U(i,g)\le J(7,21i,g).
$$
This is a comparison, not an identification of $U$ with $J$.

For the component numerical budget w813017 start with $s$ at index zero of level seven.
Adding one bounds $s+1$ at index one.
Raise the bound on $s$ to index one and apply the power rule:
$$
\mathcal C(7,2,s;(s+1)^s).
$$
Multiply the two equal factors at index two, giving their product at index three.
The term $s^2$ is controlled at the same index.
Adding the products at index three, then adding $s$ and then one, gives
$$
\mathcal C(7,6,s;b(s)).
$$
The comparison for $U(9,-)$ costs $189$ iterations.
Composition therefore yields
$$
U(9,b(s))\le J(7,195,s)\le J(7,100^2,s).
$$
The first index is $195=189+6$.
The final bound is $E(100^2,s)$ in the source's abbreviation $E(j,s)=J(7,j,s)$.

The common component and projection bound in [P.M96057 55–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96057.lean#L55-L56) uses the parameter $2s+1$.
The sum $s+s$ costs one iteration and the addition of one costs another.
This gives
$$
\mathcal C(7,2,s;2s+1).
$$
The component numerical estimate at this argument and composition give
$$
\mathcal C(7,10002,s;U(9,b(2s+1))).
$$
The projection estimate applies $U(9,-)$ once more.
Using the same iteration comparison adds $189$ to the index:
$$
\mathcal C(7,10191,s;U(9,U(9,b(2s+1)))).
$$
Since $10191\le100^3$, the common function satisfies the hypothesis $c_1(s)\le J(7,100^3,s)$ used by the recursive cover.
The original double application of $U$ has been retained.
Compare [reading component growth](../Edition/P/UniformPoints/E/EffectiveIrreducibleComponentCovers.lean#L61-L71) and [reading projection assembly](../Edition/P/UniformPoints/D/DecompositionAndProjectionBounds.lean#L61-L67).

### Descending the component and image bounds to the original field

The last two calls in P.M96057 55–61 use [P.M93769 123–193](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L123-L193). Here $K/k$ is a field extension, with $k$ algebraically closed for the component and projection arguments. The point embedding is coordinatewise application of $k\to K$. We distinguish the inverse image of a set of $K$-points from the zero locus over $k$ of its vanishing ideal of polynomials with coefficients in $k$.

**Changing the coefficient field (lines 123–145).** For a polynomial $P$ over $K$, each $k$-linear functional $\ell:K\to k$ gives the polynomial

$$
P_\ell=\sum_{\alpha\in\operatorname{supp}P}\ell(P_\alpha)X^\alpha.
$$

Its total degree is at most that of $P$. At a tuple $x$ over $k$, evaluation of $P_\ell$ is $\ell(P(x))$, where $P(x)$ uses the embedded coordinates. The full linear dual separates points of $K$ as a vector space over $k$. Hence $P(x)=0$ if and only if every $P_\ell(x)=0$ (original `w807418`). Taking the union of these families for a defining family over $K$ gives equations of the same degree bound for the inverse image over $k$ (original `w657581`). There is no finite-degree hypothesis on $K/k$.

Now assume $k$ is algebraically closed. For $X$ cut out in degree $c$ over $k$, extend the coefficients of a chosen defining family $T$ to $K$, and call the resulting zero locus $Y$. It is cut out in degree $c$, and its inverse image over $k$ is exactly $X$. Moreover, every polynomial over $k$ vanishing on $X$ vanishes on $Y$ after coefficient extension (original `w548574`). Indeed the Nullstellensatz over $k$ places it in the radical of the ideal generated by $T$. The evaluation kernel at every $y\in Y$ is prime and contains that ideal, so it contains the radical. This last conclusion is stronger than the assertion about the inverse image and is used below.

**Descending the irreducible cover (lines 146–174).** The hypothesis of `irreducible_cover_of_extension` (original `w037300`) says that each set over $K$ cut out in degree $c$ is a union of at most $d$ irreducible closed subsets cut out in degree $d$. Apply it to $Y$ to obtain the finite family $\mathcal Z$. For $Z\in\mathcal Z$, let $I_k(Z)$ be the ideal of polynomials over $k$ vanishing at every point of $Z$, and put $V(Z)=V_k(I_k(Z))$. Nonemptiness and irreducibility of $Z$ over $K$ imply that $I_k(Z)$ is prime, by extending coefficients in the product test. The Nullstellensatz over $k$ gives $I_k(V(Z))=I_k(Z)$. The inverse image of $Z$ over $k$ is contained in $V(Z)$, and $V(Z)\subseteq X$ by the vanishing implication for $Y$ proved above.

One must not assume that every $V(Z)$ is already the inverse image of $Z$; that would leave its defining degree uncontrolled. The proof first shows that for each $Z$ there exists $Z'\in\mathcal Z$ with $V(Z)$ contained in the inverse image of $Z'$ (lines 158–166). Otherwise for each $Z'$ use its descended defining equations to choose a polynomial $A_{Z'}\notin I_k(Z)$ vanishing on the inverse image of $Z'$. The product of the $A_{Z'}$ vanishes on $V(Z)$ because these inverse images cover $X$. It belongs to $I_k(Z)$, contradicting primality.

For any $x\in X$, first choose a piece $Z_0$ whose inverse image contains $x$. In the finite family of the sets $V(Z)$, choose a maximal member containing $V(Z_0)$. Call it $V(Z)$. By the preceding argument it lies in the inverse image of some $Z'$, which in turn lies in $V(Z')$. Maximality yields

$$
V(Z)=V(Z')=\{u\in k^N:\text{the embedded }u\text{ belongs to }Z'\}.
$$

The source retains only those $V(Z')$ equal to the inverse images of their own pieces. They cover $X$ by the maximality argument, number at most $d$, and are nonempty irreducible closed subsets of $X$ because their defining ideals are prime. The displayed equality lets us apply `cut_out_preimage_algebraMap` to bound their defining degree by $d$. This explains why the degree bound descends without assuming that all individual pieces of the extended cover descend unchanged.

**Descending a linear image closure (lines 175–193).** For a linear map $f:k^N\to k^M$ form its graph over $X$, in $k^{N+M}$. The graph is defined by the pullbacks of the equations of $X$ along the first projection and the linear equations equating the second projection to $f$ of the first. It is cut out in degree at most $c+1$, the budget used by the source. Extend the graph equations to $K$ as above (lines 179–183), obtaining $Y$. The hypothesis of `proj` bounds the defining degree of the closure of the second-coordinate projection of $Y$ by $d$.

Its inverse image over $k$ is exactly the closure of $f(X)$ over $k$. In one direction, a polynomial over $k$ vanishing on $f(X)$ pulls back along the second projection to a polynomial vanishing on the graph. It therefore vanishes on $Y$ and then on its projected closure. In the reverse direction, let $P$ be any polynomial over $K$ vanishing on the projected image of $Y$. For every $x\in X$, the embedded graph point $(x,f(x))$ lies in $Y$, so every coefficient-functional polynomial $P_\ell$ vanishes at $f(x)$. They consequently vanish on the closure of $f(X)$ over $k$. The linear-dual criterion proves that $P$ vanishes at the embedded point of this closure. This proves the reverse inclusion. Finally `cut_out_preimage_algebraMap` transfers the degree bound $d$ to the inverse image, hence to the desired closure. No assertion that a linear image itself is closed is required.

See the [reading coefficient and component descent](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L129-L180) and [linear image descent](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L181-L199). These are the two descent arguments used by the component-and-image assembly, with the common degree and component budget $D(s)$ above.

### The final common Ackermann bound

The assembly [P.M87477 7–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87477.lean#L7-L20) (original `v685860`, reading `field_setup_consequence`) uses the component and linear-image bounds (P.M16746 64–65), the recursive cover over the field generated by independent parameters (line 66), and stability of general type under base change. The conclusion is the implication on line 67. After applying the two general-type inputs to the recursive cover, let $C$ bound the cover and $D$ the component and linear-image step. Their defining predicates give

$$
C(s)\le\operatorname{ackIterate}(21,100,s),\qquad
D(s)\le\operatorname{ackIterate}(7,100^3,s).
$$

The ambient dimension and degree parameter in the public statement are $N\le\sigma$ and $\sigma$. The source chooses the budget $s=\sigma^2+\sigma$. This bounds the dimension $N\sigma$ of the lifted space, the original dimension $N$, and the degree $\sigma$ of the pulled-back defining equations. The two bounds in lines 12–14 correspond to

$$
a=C(s),\qquad b=D(a+s).
$$

The recursive input at $s$ gives at most $a$ pieces in the lifted space, each defined in degree at most $a$. The linear-image input needs the larger parameter $a+s$ to bound both the defining degrees of the pieces and the source and target dimensions. The linear descent lemma `push` (P.M93769 111–120) then supplies an `ApproximableFamily a b` of $X(K)$ inside $X$ without increasing the number of pieces. The general-type base-change input is used in transporting the absence of dominance through the closures.

The proof avoids assuming monotonicity of $C$ or $D$ by using the indexed bounds `Control` (original `w488775`) with base input $\sigma$. Line 12 starts with $s$ in `Control 21 2 σ`. Lines 13–14 compose the stated bounds for $C$ and $D$ with the bound for $s$ and for $a+s$, raising the iteration budget as required. Line 15 uses the multiplication and addition rules, enlarging the operand budgets to the explicit common index $1000200$ before the final addition. It finishes with [P.M93769 9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L9-L15) (`v761359`, reading `ackIterate_le_ack`):

$$
\operatorname{ackIterate}(m,j,x)\le\operatorname{ack}(m+2,x+1)
\qquad(6\le m,\ j\le10^7).
$$

Here $m=21$, and the final iteration budget is within $10^7$. Consequently $ab+a+b\le B=\operatorname{ack}(23,\sigma+1)$.

The final three branches (lines 17–20) use this common bound in different ways.

- The separating-polynomial lemma with a dominance witness gives degree at most $ab\le B$ and retains both its nonvanishing and vanishing conclusions.
- The Lang cover already has at most $a\le B$ pieces of degree at most $b\le B$. Enlarge the degree bound by monotonicity of the cut-out predicate, without altering any piece or its nondominance property.
- The point-count lemma uses the general-type hypothesis on all tuples satisfying the equations of $X$, and gives cardinality at most $a\le B$.

The three branches share the cover construction. The proof of P.M93940 supplies the two general-type inputs from earlier results. See the corresponding [reading assembly](../Edition/P/UniformPoints/A/ActiveRoleAssembly.lean#L12-L25).

#### From the indexed budget to the single Ackermann value

The final comparison v761359 in [P.M93769 9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L9-L15) requires $m\ge6$ and $j\le10^7$.
The inequality w895310 first gives $J(m,j,x)\le\operatorname{ack}(m+1,j+x)$.
To absorb the argument $j+x$, put $y=\operatorname{ack}(m+1,x)$.
The two facts used by the source are $250\le y$, from w641148 at level $m+1$, and $x<y$.
They give
$$
\begin{aligned}
j+x&\le252^2(y+2)\\
&\le(y+2)^3\\
&\le(y+2)^{y+2}.
\end{aligned}
$$
For the first inequality, $j\le10^7$ and $x<y$ give $j+x\le10^7+y$. At $y=250$ this is at most $252^2(y+2)$, and the right-hand side increases by $252^2$ each time $y$ increases by one.
For the second inequality use $252\le y+2$ twice and multiply by $y+2$.
For the third use $3\le y+2$.
Apply w641148 at level $m$ with argument $y$.
The resulting upper bound satisfies
$$
\operatorname{ack}(m,y)=\operatorname{ack}(m+1,x+1)\le\operatorname{ack}(m+2,x).
$$
The monotonicity and successor equation now give
$$
\begin{aligned}
J(m,j,x)&\le\operatorname{ack}(m+1,j+x)\\
&\le\operatorname{ack}(m+1,\operatorname{ack}(m+2,x))\\
&=\operatorname{ack}(m+2,x+1).
\end{aligned}
$$
This proves the conversion with the restrictions on the level and iteration count preserved.
See [reading ackIterate_le_ack](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L14-L20).

For [P.M87477 11–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87477.lean#L11-L15), the source first uses $N\le\sigma$ to get $N\sigma\le\sigma^2$.
The fixed-argument control for $s=\sigma^2+\sigma$ is at index two of level $21$.
Indeed $\sigma$ is controlled at zero, its square at one, and the sum at two.
The recursive-cover function at argument $s$ is bounded by one hundred iterations of level $21$.
Composition gives
$$
\mathcal C(21,102,\sigma;a),\qquad a=C(s).
$$
Raise the bound for $s$ to index $102$; addition gives $\mathcal C(21,103,\sigma;a+s)$.
The component-and-image bound is $D(a+s)\le J(7,100^3,a+s)$.
Composition raises level seven to level $21$ and adds $100^3$ iterations:
$$
\mathcal C(21,1000103,\sigma;b),\qquad b=D(a+s).
$$
Thus the two operands are controlled at independent explicit indices.
The final Lean expression applies the outer add rule with common input index $1000200$.
For the inner multiplication one can enlarge both operands to $1000198$; the product is then controlled at $1000199$.
Enlarging the bound for $a$ to $1000199$ controls $ab+a$ at $1000200$.
Enlarge the bound for $b$ to $1000200$ and use the outer rule.
This gives
$$
\mathcal C(21,1000201,\sigma;ab+a+b).
$$
The output index is one greater than the explicit input index.
It is at most $10^7$, so the conversion v761359 with $m=21$ yields
$$
ab+a+b\le J(21,1000201,\sigma)\le\operatorname{ack}(23,\sigma+1).
$$
This calculation uses the particular function $C$ from the recursive cover and $D$ from the component-and-image input.
Neither function is required to be monotone.
The same two-parameter bounded family then serves all three consequences of the theorem.
Compare [reading field_setup_consequence](../Edition/P/UniformPoints/A/ActiveRoleAssembly.lean#L12-L25).

## The short deductions worth reading first

For **Uniform**, choose a generic tuple for $X$. Every covering piece has a defining equation nonzero at that tuple, since otherwise it would equal $X$ and inherit the forbidden dominance witness. Multiply these equations. The product still evaluates nontrivially at the generic tuple, vanishes on the cover and has degree at most $ab$. See `P.M93769 72–84`.

For **Count**, choose a generic tuple for each piece $Z$. If its coordinate field were larger than $k$, the coordinate polynomials and denominator $1$ would witness `Dominates N Z` by the count hypothesis. Thus each generic coordinate equals some scalar $c_i\in k$. Each equation $X_i-c_i=0$ holds on all of $Z$. This forces any two of its points to coincide, giving the bound $a$ in `P.M93769 85–110`.

Use parts 5 and 6 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to follow the two deductions and the recursion.

```sh
python3 scripts/inventory.py --read . project-04 P.M93769 | cat -n | sed -n '72,120p'
python3 scripts/inventory.py --read . project-04 P.M24442 | cat -n | sed -n '43,101p'
```

## Which generic point does each argument use?

<!-- passage-translation:start -->
The common input is a [cover](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L23)
of $P$ by **at most** $c$ pieces $Z\subseteq X$, each cut out in degree at
most $d$. No piece satisfies [the dominance condition](../Edition/P/AdditionalResults/U/UniformGeneralTypePointBounds.lean#L18-L21)
at any parameter. The two arguments use this last fact differently.
All line numbers below refer to project 04, `P.M93769`.

### One polynomial for the whole cover

[The polynomial argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L78-L90)
(`v879284`, lines 72–84) starts from a witness that $X$ satisfies the
dominance condition. This gives a tuple $\xi$ at which a polynomial
vanishes exactly when it vanishes throughout $X$.

For each $Z$, choose a defining equation $A_Z$ with
$A_Z(\xi)\ne0$. Why must one exist? If every defining equation vanished
at $\xi$, all would vanish on $X$. They cut out $Z$, so $X\subseteq Z$.
Together with $Z\subseteq X$ this would give $Z=X$, contradicting the
absence of dominance for $Z$ (lines 77–79).

Put $A=\prod_Z A_Z$. Its total degree is at most $cd$. At every point of
$P$ at least one factor vanishes. At **the same tuple $\xi$ for all
factors**, the product is nonzero. If $A$ vanished throughout $X$, it
would vanish at $\xi$ too. Thus some point of $X$ escapes the hypersurface
(lines 80–84).

### Why each piece contributes at most one point

[The counting argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L91-L116)
(`v655071`, lines 85–110) assumes that $k(\xi)$ is of general type for
every tuple over an extension field satisfying all the equations of $X$.
Here the implication goes **one way**. The tuple may satisfy extra equations.

Now choose a generic tuple $\xi$ for **one piece $Z$**. Its equations
include those of $X$ since $Z\subseteq X$ (lines 89–92). The hypothesis
therefore gives the general-type condition on $k(\xi)$. If this field
were strictly larger than $k$, we could use the $N$ coordinate polynomials
and denominator $1$ as witnesses for dominance of $Z$ at parameter $N$.
Their values generate $k(\xi)$, and the degree checks are immediate
(lines 93–101). This is forbidden, so $k(\xi)=k$.

For each $i$, write $\xi_i=c_i$ with $c_i\in k$. The equation
$X_i-c_i=0$ holds at the generic tuple of $Z$ and therefore at every
point of $Z$. Any two points agree in every coordinate (lines 102–110).
With at most $c$ pieces, the cover gives $|P|\le c$.
<!-- passage-translation:end -->

## How the bounded generic tuple is chosen

The generic-point input in the fibre construction is `heightNoetherNormalization` ([P.M16746 31–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L31-L32), original `w273120`). Its proof is [P.M70673 45–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70673.lean#L45-L97), original `w853816`, reading `generic_point_principle_of_framework`. Let $K$ be an uncountable algebraically closed extension of $\overline{\mathbb Q}$, let $\iota$ be a finite index set with $d=|\iota|$, and let $t\in K^\iota$. The statement takes a monotone function $G:\mathbb N\to\mathbb N$ with $m\le G(m)$ for every $m$. Put $R=\overline{\mathbb Q}[X_i:i\in\iota]$ and write $I(z)$ for the kernel of evaluation of $R$ at a tuple $z$.

The target is a tuple $\xi\in K^\iota$ with $I(\xi)\subseteq I(t)$, such that every polynomial satisfying `productCoeff (G n)` and vanishing at $t$ belongs to $I(\xi)$. The additional requirement `BoundedDefectTuple n ξ` means $d\le n$ and that $I(\xi)$ is generated by its members satisfying `productCoeff n`. These are bounds on both total degree and the permitted algebraic coefficients. The proof does not claim that the full kernels $I(\xi)$ and $I(t)$ are equal. The stated upper bound for $n$ is the $(d+1)$-st iterate in the recurrence

$$
b_0=d,\qquad b_{j+1}=U(30,G(b_j)).
$$

In [P.M70673 37–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70673.lean#L37-L43), original `w736350`, the evaluation kernel $I(t)$ is prime. Given an ideal $J\subseteq I(t)$ generated by polynomials of size $G(m)$ with $d\le m$, choose a minimal prime $\mathfrak q$ over $J$ lying inside $I(t)$. The supplied tuple-and-ideal closure bound, used with an empty auxiliary index set, gives bounded generators for $\mathfrak q$ at size $U(30,G(m))$. This is the step that accounts for the factor $U(30,-)$ in the recurrence.

The induction at stage $j$ has two alternatives (lines 53–54). Either the desired tuple already exists with $n\le b_j$, or there is a prime ideal $\mathfrak p\subseteq I(t)$ generated by its size-$b_{j+1}$ members and of height at least $j$. For $j=0$, take the ideal generated by all size-$G(d)$ polynomials vanishing at $t$ and apply the preceding minimal-prime step. Height at least zero is automatic. A previously successful tuple stays successful because $b_j\le b_{j+1}$.

In the prime-ideal branch, test whether all size-$G(b_{j+1})$ relations of $t$ lie in $\mathfrak p$ (lines 68–72). If so, realize $\mathfrak p$ as an evaluation kernel $I(\xi)$ in $K$ and take $n=b_{j+1}$. This realization is [P.M66159 7–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M66159.lean#L7-L29), original `v602423` and `gen`. The coefficient field is countable, so the fraction field of the polynomial ring modulo $\mathfrak p$ is countable. The uncountable algebraically closed field $K$ has an infinite transcendence basis over the coefficient field. A transcendence basis of that countable fraction field embeds into it. The resulting injection on the algebra generated by the basis extends to the whole fraction field by algebraic closedness. The images of the residue classes of the variables then give the tuple with precisely kernel $\mathfrak p$.

Otherwise, choose a size-$G(b_{j+1})$ polynomial vanishing at $t$ but not in $\mathfrak p$ (lines 73–76). Add all such bounded vanishing relations to $\mathfrak p$ by taking the sum with the ideal generated by the size-$G(b_{j+1})$ relations of $t$. The old generators have size $b_{j+1}\le G(b_{j+1})$, so the sum is generated at the new input size. It is still contained in $I(t)$. Apply the minimal-prime step again, now with $m=b_{j+1}$, obtaining $\mathfrak q\subseteq I(t)$ with bounded generators at size $b_{j+2}$. Since the missing relation lies in $\mathfrak q$ but not in $\mathfrak p$, the inclusion $\mathfrak p\subsetneq\mathfrak q$ is strict. The prime-height inequality gives $\operatorname{ht}(\mathfrak q)\ge\operatorname{ht}(\mathfrak p)+1\ge j+1$ (lines 77–93).

At stage $d+1$ the prime-ideal alternative is impossible. Every prime of $R$ has height at most $d$, by the Krull dimension of a polynomial ring over a field (lines 29–35 and 94–97). Thus the successful tuple exists with $n\le b_{d+1}$, exactly the stated iterated bound. Compare [the reading proof](../Edition/P/UniformPoints/B/BoundedGenerationOfVanishingIdeals.lean#L23-L103) and [the prime-realization lemma](../Edition/P/UniformPoints/G/GenericPointsInLargeFields.lean#L13-L35).
