# Uniform Bombieri–Lang, one cover and three consequences

The key object is a cover of the points by irreducible sets that admit no nontrivial general-type quotient in the sense below. Once you know this cover, you can multiply equations to prove non-density or show that each piece contains at most one point. The two deductions need different hypotheses.

The [project-04 reading edition](../EntryPoints/project-04/UniformBombieriLang.lean#L37-L59) follows `Statements.UniformBombieriLangProved 4–22`. Eleven definition comparisons are reflexive. The final `w823025.w765667` uses a second reflexive equality with a conjunction of three theorem types. In `P.M99965 4–6` the three proofs are projections of `v566686` in `P.M84170 6–7`. This is a source walkthrough of the Alpöge–Anonymous–Claude release. The checks here concern file hashes and locations. They do not independently verify the mathematical inputs or rebuild Lean.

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

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $g$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

### How the height input reaches the three conclusions

The intermediate assembly in [P.M93940 20–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L34) is a chain of applications of earlier theorems. Its single explicit height input in the final declaration is `w085426 : v805736`, the alternative of [P.M16746 26–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L26-L28) (reading name `ExceptionalOrBoundedHeight`). It is not itself a uniform point-count bound. The following table records the direct dependencies on declarations of this assembly module; each row also invokes earlier framework results, which remain explicit in the source.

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

Here “none” means no direct call to another declaration in this module, not an assumption or an axiom. In particular the mathematical contents should be read from the result types, not inferred solely from the reading names.

There are two useful distinctions in the middle of the chain. The result of line 28 is `GeneralTypeSubfieldOfFiberPower` (P.M16746 54–56): a bounded array in a fibre realizes the common relations of arrays in that fibre, and its coordinates together with the parameters generate a field containing a nontrivial general-type subfield. Line 29 uses that result, the bounded presentation of line 26 and the lattice-model result of line 20 to obtain `PolynomialObstructionOnFiberPower` (P.M16746 57–59). This is a polynomial with both a nonvanishing array and a rational-specialization vanishing condition, not just another general-type subfield. The height input enters this obstruction through line 20, not through line 28.

Line 30 then combines the generic-point principle, dominance transfer, and the obstruction to obtain the bounded separator for equations with coefficients in the field generated by independent parameters. Line 32 applies the recursive cover theorem to that separator and the component bound. Line 33 applies the finite-extension assembly to the resulting cover and the same component-and-image bound. Its result still takes the two general-type inputs required by P.M16746 67. Line 34 supplies those inputs explicitly (original `w287517` and `v440608`; reading names `ratio_generation_certificate` and `power2`). Thus the conjunction is obtained by application of the proved assembly, not by adding three separate hypotheses asserting its conclusions.

See the [reading assembly](../Edition/P/UniformPoints/U/UniformLangAndCountingAssembly.lean#L24-L38).

### How the height dichotomy gives a polynomial on the model

The first arrow of the assembly is [P.M09286 9–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09286.lean#L9-L26), original v663616, reading name shearedGrading. The result is the predicate LatticeModel (P.M16746 29–30), not yet the fibre-power obstruction. For a bounded tuple $w:\sigma\to K$ whose generated field over $\overline{\mathbb Q}$ is of general type and not the bottom intermediate field, it provides a polynomial $P$ over $\overline{\mathbb Q}$ outside the evaluation kernel of $w$. This polynomial vanishes at every tuple $y$ with coordinates in the designated exceptional field at $g$ and with evaluation kernel containing that of $w$. The polynomial-size predicate includes coefficient bounds, not only a total-degree bound.

Let $C$ be the function supplied by the height dichotomy. The exact choices at lines 10–13 are

$
h=U(40,g+g),\qquad b=C(h)+h,\qquad B(g)=U(4,b).
$

Here $U(i,s)$ is the source's iterated growth function, not a new constant. The proof constructs the bound on $B(g)$ using P.M69354 59–61, namely $U(i,s)\le\operatorname{ackIterate}(7,21i,s)$, and the given bound on $C$. The indexed Control composition and addition rules yield the required bound $\operatorname{ackIterate}(19,100^2,g)$, without requiring monotonicity of $C$.

There are three auxiliary results in [P.M73880 63–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L63-L118).

* Lines 63–89 (v452872, transportModel) give a rational model $E$ generated by a tuple $x$, with selected transcendence basis $x\circ T$ and bounded algebraic descriptions at $h$. The basis has $n+1$ coordinates: the zero-transcendence-degree case would force the original generated field to be the bottom field because $\overline{\mathbb Q}$ is algebraically closed. For $e:\operatorname{Fin}(|\sigma|)\simeq\sigma$, the tuple $w\circ e\circ T$ is algebraically independent over $\overline{\mathbb Q}$. Crucially, if $\ker(\operatorname{ev}_w)\subseteq\ker(\operatorname{ev}_y)$ over $\overline{\mathbb Q}$ and $\phi\circ y'=y\circ e$, the model lemma gives the corresponding inclusion of the rational evaluation kernels for $x,y'$.
* Lines 91–110 (v122109, one2) construct a **single** polynomial outside the evaluation kernel of $w$ that vanishes whenever the selected coordinates of $y$ satisfy an exceptional relation at budget $b$, or the first selected coordinate satisfies the bounded-element predicate at $U(1,b)$. In the relation branch the proof maps the nonzero integer polynomial into $\overline{\mathbb Q}$; in the bounded-element branch it uses the linear polynomial $y(f(0))-X_0$, where $f=e\circ T$. Algebraic independence of $w\circ f$ ensures that renaming either relation to the full coordinate set cannot put it in the evaluation kernel of $w$. The bounded prime-ideal input supplies a common polynomial divisible by each such renamed relation. This explains why the polynomial can be chosen before the specialization $y$.
* Lines 112–118 (w086941, binaryEquiv) provide a number field $F$ and an embedding $\phi:F\to\overline{\mathbb Q}$ containing lifts of all elements in the exceptional field at $g$. Both the degree and absolute discriminant of $F$ are at most $U(1,g)$. For $c\ge g$, an element of $F$ of logarithmic height at most $c$ maps to an element satisfying the bounded-element predicate at $U(1,c)$. The source uses the normalized height identity with the factor $1/[F:\mathbb Q]$.

Return now to P.M09286 14–26. The inequalities $g\le h$ and $U(1,g)\le h$ allow the height dichotomy to be applied to $x$ and the lifts $y'$ of the specialization. Its relation branch transports the exceptional relation through $\phi$ and enlarges the budget from $C(h)$ to $b$. Its height branch bounds every coordinate of $y'$, but the polynomial from one2 needs only the coordinate $y'(T(0))$. The bounded-element result with $c=b$ therefore gives exactly the other branch of one2. Both branches imply that the already chosen $P$ vanishes at $y$; the original nonvanishing on $w$ is unchanged. This is the arithmetic input used at P.M93940 20 and 29.

See the [reading assembly](../Edition/P/UniformPoints/L/LatticeModelAssembly.lean#L14-L31) and [rational model lemmas](../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L69-L124).

### How a bounded family of equations becomes a parameterized fibre

The separating-polynomial input for equations over $\Omega=\mathbb Q(t)$ is constructed in [P.M65767 18–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M65767.lean#L18-L63) (original `w856426`, reading `uniform_box_bound_of_inputs`). Its conclusion is the predicate `UniformBoxBoundFromDominance` in P.M16746 61–63. It assumes bounded-degree defining equations with coefficients in $\Omega$ and a dominance witness for $S$. It does not yet treat arbitrary coefficients in $k$; the next subsection explains the separate descent that removes this restriction.

First replace the possibly infinite family $T$ by a family $(g_i)_{i<n}$ chosen from $T$ with the same zero set. The finite-subset lemma gives $n\le(s+1)^N$, where $N\le s$ is the ambient dimension. For each $g_i$, the bounded monomial expansion uses indices $\alpha\in(\operatorname{Fin}(s+1))^{\operatorname{Fin}N}$, with coefficients $a_{i,\alpha}$ either zero or actual coefficients of $g_i$. Consequently every $a_{i,\alpha}$ lies in $\Omega$; the argument does not require the coefficient tuple to be algebraically independent.

Replace these coefficients by independent *variables* in universal polynomials over $\overline{\mathbb Q}$, denoted `wittVariables N s i` in the reading edition. Their specialization at $(a_{i,\alpha})$ evaluates to $g_i$ in every ambient field used in the proof. In particular the fibre of the universal family at that tuple is exactly the original common zero set, after interpreting the equations in the ambient field. This equality is used twice: to transport dominance to the enlarged field, and to identify the final hypersurface conclusion back over $k$ (lines 41–46 and 52–63).

The source uses a specific budget, not an unspecified effective constant. Put $q=(s+1)^s$ and

$
b(s)=q^2+s^2+s+1.
$

The coefficient-variable index set has cardinality $n(s+1)^N\le q^2$. Thus its cardinality plus $N+1$ is at most $b(s)$. The bounds on the degrees and integer coefficients of the universal polynomials give the required `productCoeff` predicate at $b(s)$. The first two auxiliary lemmas in the module (original `w428105` and `w411932`) control this budget and the composition of the framework's growth functions.

Embed $\overline{\mathbb Q}$ in $k$, using algebraic closedness and characteristic zero, and take the common extension $K$ supplied by the framework. The generic-point principle gives a parameter tuple $\eta$ with size parameter $m$; the proof enlarges the universal-equation budget to $m+b(s)$. The dominance-transfer input is applied first, and its output is passed to the fibre-power obstruction input. The latter supplies a polynomial $P$ in the parameter variables and $r$ copies of the $N$ point variables, where

$
r\le C_2(m+b(s)),\qquad
C_2(u)\le\operatorname{ackIterate}(19,100^3,u).
$

The two conclusions of this obstruction must be kept distinct: $P$ is nonzero on at least one array in the fibre over $\eta$, and vanishes on rational arrays satisfying the specialized fibre equations and the prescribed parameter relations. It is not yet a polynomial in just the $N$ original point variables. This is exactly the type of the obstruction predicate in [P.M16746 57–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L57-L59).

Finally the source controls the total variable budget $n(s+1)^N+rN+1$ and the polynomial bound with `Control 19 (100 ^ 4) (m + budget s)`. It separately bounds $\operatorname{ackIterate}(19,100^3,m+b(s))$ by `Control 20 (100 ^ 1) s` using the bound on $m$ and the two auxiliary lemmas. The last line invokes `normalize_with_positions` (original `v537254`) with the original algebraic-independence hypothesis on $t$, membership of the actual coefficients in $\Omega$, the specialization data, and the nonvanishing and vanishing witnesses. Its output is transported along the fibre equality over $k$, yielding the desired bounded hypersurface. This last invocation is an earlier proved input in the source chain, not an additional assumption of the published theorem.

See the [reading proof](../Edition/P/UniformPoints/U/UniformBoxGrowthAssembly.lean#L16-L68). The composition in [P.M93940 20–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L30) supplies the generic-point, dominance-transfer and fibre-power inputs before passing this bounded hypersurface result into the recursive cover.

### From an obstruction on a fibre power to a single-point separator

The last invocation in the preceding argument is [P.M73481 155–173](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L155-L173), original `v537254`, reading `normalize_with_positions`. Let $F=\overline{\mathbb Q}$, let $k$ be algebraically closed of characteristic zero, and let $K/k$ be the ambient field extension with the compatible $F$-algebra structures in the statement. Write $I(z)$ for the kernel of polynomial evaluation at a tuple $z$ over $F$. For actual parameters $\kappa\in k^\iota$ with coordinates in $\Omega=\mathbb Q(t)$, put

$
S=\{u\in k^N:A(\kappa,u)=0\text{ for every }A\in T\}.
$

The equations $T$ and obstruction $P$ have the bounded-coefficient predicate at $\gamma$, and $|\iota|+nN+1\le\gamma$. The separate degree hypothesis on $P$ is $\deg P\le B$. The parameter hypothesis `FrameworkConditions (U 9 γ) (defectIdeal Qbar η)` gives $I(\eta)\subseteq I(\kappa)$ (with $\kappa$ viewed in $K$), and the reverse implication for vanishing of polynomials satisfying the indicated bounded-coefficient predicate. In lines 166–167, the equivalence-extension input extends this bounded agreement of the parameter tuples to the combined parameter and point tuples: there is an array $w\in k^{n\times N}$ whose combined tuple $(\kappa,w)$ agrees with $(\eta,x)$ on vanishing of polynomials satisfying the predicate at $\gamma$.

For a defining equation $A\in T$, the variable injection sends a point index $l$ to $(i,l)$ and leaves parameter indices unchanged. Renaming along this injection preserves the required predicate. The evaluation identity in lines 162–164 identifies the renamed equation on the combined tuple with $A$ on row $i$. Thus every row of $w$ belongs to $S$, while $P(\kappa,w)\ne0$ by the reverse implication of bounded agreement (lines 168–169).

It remains to show vanishing of $P(\kappa,y)$ for every array $y$ of rows in $S(\Omega)$. This is not a direct application of the rational-specialization hypothesis: these coordinates need not be rational numbers. The source invokes [P.M73481 76–105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L76-L105) (original `v343061`, reading `embed2`). Its argument works for any characteristic-zero coefficient field algebraic over $\mathbb Q$. In this invocation it is $F$.

For a finite tuple $z$ with coordinates in $\mathbb Q(t)$, represent each coordinate by $p_i(t)/q_i(t)$ with $p_i,q_i\in\mathbb Q[X_t]$ and $q_i(t)\ne0$. If the original representation has zero denominator, the proof replaces it by $0/1$. Algebraic independence of $t$ extends from $\mathbb Q$ to the algebraic coefficient field. The rational-substitution lemma (original `w348245`, lines 61–75) writes the substituted evaluation of any polynomial $Q$ as a quotient $H_Q/D_Q$ with nonzero denominator whenever all the $q_i$ evaluate nontrivially. It constructs this representation by polynomial induction, using common denominators for addition and multiplying numerator and denominator by $p_i,q_i$ for multiplication by a variable.

If $Q(z)=0$, algebraic independence forces the numerator $H_Q$ to be the zero polynomial. Hence every rational substitution of the independent parameters that avoids the denominator zeros produces a rational tuple $r$ with $I(z)\subseteq I(r)$. If $P$ vanishes on all rational tuples with this ideal inclusion, its substituted numerator $H_P$ vanishes at all such substitutions. More precisely, the polynomial $H_P\prod_i q_i$ vanishes at every rational assignment: at a denominator zero this is automatic, and elsewhere it follows from the rational-vanishing hypothesis. The infinite rational grid detects zero polynomials, including in the possibly infinite variable set $t$ since each polynomial has finite support. Each denominator polynomial is nonzero, so $H_P=0$. Evaluation at $t$ gives $P(z)=0$. This argument introduces no degree increase into the final separator: it proves a vanishing implication for the original $P$.

In lines 170–173 the tuple to which this lemma is applied is $z=(\kappa,y)$. A rational tuple with $I(z)\subseteq I(r)$ splits into parameter and point blocks $(v,v')$. Renaming a polynomial in parameter variables alone gives $I(\eta)\subseteq I(v)$, using $I(\eta)\subseteq I(\kappa)$. Renaming the equations of $T$ into each point row shows that every row of $v'$ solves the fibre equations over $v$. These are exactly the two hypotheses of the assumed rational obstruction; it follows that $P(v,v')=0$, and the preceding lemma gives $P(\kappa,y)=0$.

Finally [P.M73481 106–134](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L106-L134) (original `v957260` and `v062926`, reading `indexWeight` and `box_bound_of_separating_polynomial`) removes the point-row multiplicity without increasing the degree. Suppose no degree-$B$ polynomial vanishes on $S(\Omega)$ without vanishing on all of $S$. Induct on a finite set $J$ of row indices allowed to range over $S$ rather than $S(\Omega)$. For $J=\varnothing$, vanishing is the result just proved. In the successor step, freeze the parameters and every row except the newly allowed row $j$; replace that row by the $N$ variables. This gives a polynomial over $k$ of degree at most $\deg P\le B$, since each substituted expression is a constant or a variable. It vanishes on $S(\Omega)$ by the induction hypothesis, so the assumption forces it to vanish on $S$. This proves the successor case. Taking $J$ to be the full index set makes $P$ vanish at the witness array $w$, a contradiction.

The conclusion is therefore precisely a polynomial over $k$ of total degree at most $B$, vanishing on $S(\Omega)$ and nonzero somewhere on $S$. It is not a claim that the obstruction in $nN+|\iota|$ variables is itself the desired polynomial in $N$ variables. The degree bound survives the last step because the substitutions are affine-linear (in fact constants and coordinate variables). See the [reading proof](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L66-L139) and [final assembly of this lemma](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L160-L178).

### Why the separating polynomial need not assume equations over the small field

Before the recursion, [P.M24442 12–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L12-L37) (original `v879284`, reading `exists_vanishing_polynomial2`) removes a coefficient-field restriction on the separating-polynomial input. Put $\Omega=\mathbb Q(t)$. The input $H$ supplies a degree-$c$ separator for a dominated set defined by equations of degree at most $\delta$ whose coefficients lie in $\Omega$. The set $Z$ in the conclusion is only cut out in degree $\delta$ over $k$. The conclusion retains its dominance hypothesis and gives a separator of degree at most $\max(\delta,c)$.

Let $\mathcal S$ be the set of all polynomials over $k$ of degree at most $\delta$ whose coefficients belong to $\Omega$ and which vanish at every point of $Z(\Omega)$. This is the set named `coeffSubalgebra` in the reading module (original `w719710`); the proof uses it as a set, not as a subalgebra. There are two cases, corresponding exactly to the `by_cases` at original line 18.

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

where $\iota_*:\Omega[X]\to k[X]$ is coefficient extension. This requires no finiteness assumption on $k/\Omega$: only the coefficient span of the particular polynomial is finite-dimensional. The zero polynomial is included by allowing an empty basis. The proof reconstructs $A$ coefficient by coefficient using the basis expansion and the vanishing of coefficients outside its support.

The companion lemma [P.M36474 39–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M36474.lean#L39-L45) (original `w268712`) says that at a point $x\in\Omega^N$,

$$
A(\iota x)=0\quad\Longleftrightarrow\quad
B_i(x)=0\text{ for every }i<n.
$$

Evaluation gives the sum $\sum_i B_i(x)u_i$, and linear independence over $\Omega$ gives the forward direction; zero coefficients give the converse. It is essential here that the evaluated coordinates lie in $\Omega$, not just in $k$.

Returning to P.M24442, each $\iota_*(B_i)$ belongs to $\mathcal S$: its degree is at most $\deg A\le\delta$, its coefficients lie in $\Omega$, and the evaluation lemma applies to every point of $Z(\Omega)$ because $A$ vanishes there. Thus any common zero of $\mathcal S$ annihilates every summand of $A$, hence annihilates $A$. Doing this for every original defining equation proves the reverse inclusion. The same set $Z$ is now presented by $\mathcal S$ with the coefficient restriction required by $H$. Apply $H$ with the original dominance witness, and enlarge its degree bound $c$ to $\max(\delta,c)$ (lines 32–33).

This is a descent of the **defining equations in one branch**, not an assumption that every set over $k$ is defined over $\Omega$. In the other branch no descent is needed because the separating polynomial has already been found. See the corresponding [reading proof](../Edition/P/UniformPoints/R/RecursiveNondominatingPointCovers.lean#L18-L43) and [coefficient lemmas](../Edition/P/UniformPoints/I/IndependentCoefficientDecomposition.lean).

### How the recursive cut controls both the number and the degree

The recurrence in project 04, [P.M24442 lines 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L39-L41) (`w732326`, reading name `DegreeBound2`) uses two functions $c_1,c_2$. The first bounds the number and defining degrees of irreducible components, the second bounds the degree of a separating polynomial. Write $D(n,\delta)=\mathrm{DegreeBound2}(c_1,c_2,n,\delta)$. Then

$$
D(0,\delta)=c_1(\delta),\qquad
B_1=\max(\delta,c_1(\delta)),\quad
B_2=\max(B_1,c_2(B_1)),\quad
B_3=D(n,B_2),
$$
$$
D(n+1,\delta)=B_1(B_3+1)+B_1+B_3.
$$

In the [induction](../Edition/P/UniformPoints/R/RecursiveNondominatingPointCovers.lean)
(original `w545244`, P.M24442 43–101), the invariant is
$N<\operatorname{ht}(I_Z)+n$ for every irreducible piece $Z$ of the current set.
At $n=0$, the component decomposition and the bound $\operatorname{ht}(I_Z)\le N$ contradict this invariant for any component, so the base case is vacuous on each member of the cover.

For the successor case, first decompose $X$ into at most $c_1(\delta)\le B_1$ components, with defining degrees at most $B_1$. For a component $Z$ admitting a dominance witness, choose the separator $P$ of degree at most $B_2$. Its zero set inside $Z$ contains all the relevant $\Omega$-points of $Z$, but not a point at which $P\ne 0$. In particular, for each irreducible component $Y$ of this cut,

$$
I_Z\subsetneq I_Y.
$$

Indeed, inclusion follows from $Y\subseteq Z$; strictness is witnessed by $P\in I_Y\setminus I_Z$. The height inequality for comparable prime ideals gives $\operatorname{ht}(I_Z)+1\le\operatorname{ht}(I_Y)$, so the successor invariant implies $N<\operatorname{ht}(I_Y)+n$. The original proof therefore invokes the induction hypothesis with input degree $B_2$, and it obtains at most $B_3$ pieces of degree at most $B_3$. Each resulting piece is irreducible relative to $X$: the proof combines its equations with containment in the original component, retaining its nonemptiness and product criterion.

If the component has no dominance witness, retain it unchanged as a singleton family. Thus either branch gives at most $B_3+1$ pieces, all with defining degrees at most $B_1+B_3$. The union has at most $B_1(B_3+1)$ pieces. Adding the two bounds yields exactly the successor recurrence above; the argument does not require the pieces to be disjoint.

The next theorem (original `w841360`, reading name `recursive_cover_bound_le`) assumes
$c_1(s)\le \operatorname{ackIterate}(7,100^3,s)$ and
$c_2(s)\le \operatorname{ackIterate}(20,100,s)$.
It bounds $D(n,\delta)$ by
$\operatorname{ackIterate}(20,1000200(n+1),\delta)$.
The final theorem in the module uses $n=s+1$ and $\delta=s$: the initial invariant follows from $N\le s$ and nonnegativity of ideal height. This is why the iteration starts at $s+1$, rather than at a fixed number of cuts.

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

### The final common Ackermann bound

The assembly [P.M87477 7–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87477.lean#L7-L20) (original `v685860`, reading `field_setup_consequence`) takes the two inputs from P.M16746 64–67: the recursive cover over the field generated by independent parameters, and the component and linear-image bounds. After applying the two general-type inputs to the first, write their bounding functions as $C,D$, respectively. Their defining predicates give

$$
C(s)\le\operatorname{ackIterate}(21,100,s),\qquad
D(s)\le\operatorname{ackIterate}(7,100^3,s).
$$

The ambient dimension and degree parameter in the public statement are $N\le\sigma$ and $\sigma$. The source chooses the budget $s=\sigma^2+\sigma$. This bounds the dimension $N\sigma$ of the lifted space, the original dimension $N$, and the degree $\sigma$ of the pulled-back defining equations. The two bounds in lines 12–14 correspond to

$$
a=C(s),\qquad b=D(a+s).
$$

The recursive input at $s$ gives at most $a$ pieces in the lifted space, each defined in degree at most $a$. The linear-image input is applied with parameter $a+s$, not merely $s$: it must bound the degrees of equations for each piece as well as the source and target dimensions. The linear descent lemma `push` (P.M93769 111–120) then supplies an `ApproximableFamily a b` of $X(K)$ inside $X$ without increasing the number of pieces. The general-type base-change input is used in transporting the absence of dominance through the closures.

The original proof does not claim that $C$ or $D$ is monotone. Instead it uses the indexed bounds `Control` (original `w488775`) with base input $\sigma$. Line 12 starts with $s$ in `Control 21 2 σ`. Lines 13–14 compose the stated bounds for $C$ and $D$ with the bound for $s$ and for $a+s$, raising the iteration budget as required. Line 15 uses the multiplication and addition rules, enlarging the operand budgets to the explicit common index $1000200$ before the final addition. It finishes with [P.M93769 9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L9-L15) (`v761359`, reading `ackIterate_le_ack`):

$$
\operatorname{ackIterate}(m,j,x)\le\operatorname{ack}(m+2,x+1)
\qquad(6\le m,\ j\le10^7).
$$

Here $m=21$, and the final iteration budget is within $10^7$. Consequently $ab+a+b\le B=\operatorname{ack}(23,\sigma+1)$.

The final three branches (lines 17–20) use exactly this common bound:

- The separating-polynomial lemma with a dominance witness gives degree at most $ab\le B$ and retains both its nonvanishing and vanishing conclusions.
- The Lang cover already has at most $a\le B$ pieces of degree at most $b\le B$. Enlarge the degree bound by monotonicity of the cut-out predicate, without altering any piece or its nondominance property.
- The point-count lemma uses the general-type hypothesis on all tuples satisfying the equations of $X$, and gives cardinality at most $a\le B$.

In particular, the three branches share the same construction of the cover but not the same extra hypotheses. The two general-type inputs to the assembly are supplied by the earlier proof chain; they are not extra assumptions of the published statement. See the corresponding [reading assembly](../Edition/P/UniformPoints/A/ActiveRoleAssembly.lean#L12-L25).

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
