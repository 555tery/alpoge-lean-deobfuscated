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

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $g$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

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

There are three auxiliary results in [P.M73880 63–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L63-L118).

* Lines 63–89 (`v452872`, `transportModel`) give a general-type rational model $E/\mathbb Q$ generated by a tuple $x$, with selected transcendence basis $x\circ T$ and bounded algebraic descriptions at $h$. The basis has $n+1$ coordinates. Transcendence degree zero would force the original generated field to be the bottom field because $\overline{\mathbb Q}$ is algebraically closed. For $e:\operatorname{Fin}(|\sigma|)\simeq\sigma$, the tuple $w\circ e\circ T$ is algebraically independent over $\overline{\mathbb Q}$. If $\ker(\operatorname{ev}_w)\subseteq\ker(\operatorname{ev}_y)$ over $\overline{\mathbb Q}$ and $\phi\circ y'=y\circ e$, the model lemma gives the corresponding inclusion of the rational evaluation kernels for $x,y'$.
* Lines 91–110 (`v122109`, `one2`) construct a **single** polynomial outside the evaluation kernel of $w$ that vanishes whenever the selected coordinates of $y$ satisfy an exceptional relation at budget $b$, or the first selected coordinate satisfies the bounded-element predicate at $U(1,b)$. In the relation branch the proof maps the nonzero integer polynomial into $\overline{\mathbb Q}$. In the bounded-element branch it uses the linear polynomial $y(f(0))-X_0$, where $f=e\circ T$. Algebraic independence of $w\circ f$ ensures that renaming either relation to the full coordinate set cannot put it in the evaluation kernel of $w$. The bounded prime-ideal input supplies a common polynomial divisible by each such renamed relation. This explains why the polynomial can be chosen before the specialization $y$.
* Lines 112–118 (`w086941`, `binaryEquiv`) provide a number field $F$ and an embedding $\phi:F\to\overline{\mathbb Q}$ such that every element of the exceptional field at $g$ has a preimage under $\phi$. Both the degree and absolute discriminant of $F$ are at most $U(1,g)$. For $c\ge g$, an element of $F$ of logarithmic height at most $c$ maps to an element satisfying the bounded-element predicate at $U(1,c)$. The source uses the normalized height identity with the factor $1/[F:\mathbb Q]$.

Return now to P.M09286 14–26. The inequalities $g\le h$ and $U(1,g)\le h$ allow the height dichotomy to be applied to $x$ and the lifts $y'$ of the specialization. Its relation branch transports the exceptional relation through $\phi$ and enlarges the budget from $C(h)$ to $b$. Its height branch bounds every coordinate of $y'$, but the polynomial from `one2` needs only the coordinate $y'(T(0))$. The bounded-element result with $c=b$ therefore gives exactly the other branch of `one2`. Both branches imply that the already chosen $P$ vanishes at $y$ while $P(w)\ne0$. This is the arithmetic input used at P.M93940 20 and 29.

See the [reading assembly](../Edition/P/UniformPoints/L/LatticeModelAssembly.lean#L14-L31) and [rational model lemmas](../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L69-L124).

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

### Selecting a point on a prescribed minimal prime

The auxiliary input `MinimalPrimeBoundedPoints` (P.M16746 42–43) is used at P.M93940 25–26 to obtain bounded subfield generators. Its proof is [P.M02556 173–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L173-L230), original `v044035`. Let $K$ be an uncountable algebraically closed field over $\overline{\mathbb Q}$. Take finite index sets $\iota,\pi$ for the parameters and points with $|\iota|+|\pi|\le s$. The set $S\subseteq K^\iota\times K^\pi$ must be invariant under the bounded vanishing tests of P.M33179 27–28. If two tuples have the same vanishing polynomials among those over $\overline{\mathbb Q}$ satisfying `productCoeff s`, either both belong to $S$ or neither does.

Fix $\kappa\in K^\iota$ and write $A=\{p:(\kappa,p)\in S\}$. In this paragraph $I(p)$ is the kernel of evaluation at $p$ for polynomials over $K$. For each minimal prime $\mathfrak q$ of the vanishing ideal of $A$, the conclusion chooses **one** point $p\in A$ with $\mathfrak q\subseteq I(p)$. Each coordinate $p_l$ has a bounded polynomial relation over the parameters, with a witness of nonvanishing when just the distinguished variable is changed. The conclusion does not require $I(p)=\mathfrak q$.

The component-isolating lemma [P.M02556 55–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L55-L77) (original `v709014`) uses the fibre-ideal bound $B=U(9,s)$. For each other minimal prime $\mathfrak r$, choose a polynomial of degree at most $B$ in $\mathfrak r\setminus\mathfrak q$. If every bounded-degree generator of $\mathfrak r$ belonged to $\mathfrak q$, minimality would force equality. For $\mathfrak r=\mathfrak q$, use $1$. Their product $f$ has degree at most $D=B^2$, is outside $\mathfrak q$, and hence is nonzero somewhere on $A$. If $f(p)\ne0$ for $p\in A$, a minimal prime contained in $I(p)$ must be $\mathfrak q$, since the factor for any other minimal prime would vanish. This proves the required inclusion.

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
$
T:k[X_\sigma,Y_\tau]\longrightarrow K_0[Y_\tau],
\qquad X_i\longmapsto t_i,\quad Y_l\longmapsto Y_l.
$
For any embedding $i:K_0\to M$ over $k$ and tuple $y$ over $M$, the source verifies
$
\operatorname{eval}_{i,y}(T(B))=B(i(t),y)
$
by polynomial induction. The cases of a variable in the parameter block and in the point block use different substitutions.

Equip $K$ and $F$ with their $K_0$-algebra structures via $j$ and $j'$. The evaluation ideal $J=I_{K_0}(x')$ is prime, and $T(A)\notin J$ by the evaluation identity. Over the algebraically closed field $F$, the vanishing ideal over $K_0$ of the zero locus of $J$ is $J$, by the prime-ideal form of the Nullstellensatz used in line 35. Consequently there is an $x\in F^\tau$ in that zero locus with $T(A)(x)\ne0$. For each $B$ vanishing at $(\eta',x')$, the identity shows $T(B)\in J$, so $T(B)(x)=0$. Applying the same identity on the $F$ side yields
$
I_k(\eta',x')\subseteq I_k(\eta,x),\qquad A(\eta,x)\ne0.
$
In particular, this construction does not claim equality of the full joint ideals. It retains all the old relations and one specified nonrelation.

**Use the witness to rule out a smaller prime.** Suppose $I\subseteq I_k(\eta,\xi)$, and every parameter relation $B\in I_k(\eta)$, renamed into the parameter block, belongs to $I$. Suppose also that every $x$ with $I\subseteq I_k(\eta,x)$ satisfies $I_k(\eta,\xi)\subseteq I_k(\eta,x)$. Let $\mathfrak q$ be a prime with
$
I\subseteq\mathfrak q\subseteq I_k(\eta,\xi).
$
The realization part of the common-field input produces an extension $E$ and a tuple $z=(\eta',x')$ in $E$ whose evaluation ideal is exactly $\mathfrak q$. The inclusion $\mathfrak q\subseteq I_k(\eta,\xi)$ implies $I_k(\eta')\subseteq I_k(\eta)$ after restricting to the parameter block. Conversely every relation in $I_k(\eta)$ becomes an element of $I$, hence of $\mathfrak q$, after renaming. This gives $I_k(\eta')=I_k(\eta)$.
If some $A\in I_k(\eta,\xi)$ did not belong to $\mathfrak q$, then $A(\eta',x')\ne0$. Apply the preceding witness-preserving construction to obtain $x$ over $F$ with
$
I\subseteq\mathfrak q\subseteq I_k(\eta,x),
\qquad A(\eta,x)\ne0.
$
The third hypothesis would imply $I_k(\eta,\xi)\subseteq I_k(\eta,x)$, contradicting $A\in I_k(\eta,\xi)$. Thus $\mathfrak q=I_k(\eta,\xi)$, which proves membership in the minimal-prime set. The argument uses equality only on the parameter block and uses a one-sided ideal inclusion on the joint tuple.
See [reading `ext` and `defect_ideal_mem_minimal_primes`](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L25-L54).

**Check all three hypotheses for the ideal of the array.** In P.M14100 39–57 set $\sigma=\iota\sqcup(\operatorname{Fin}(n)\times\operatorname{Fin}(N))$ and use the ideal $I$ of the preceding summary. For each row $i$, the map from $\iota\sqcup\operatorname{Fin}(N)$ to $\sigma$ acts by the identity on $\iota$ and sends $l$ to $(i,l)$ on the other block. Evaluation of the renamed equation is exactly evaluation of the original equation on that row; this is the identity in lines 46–49. The two kinds of generators of $I$ vanish on the array $(\eta,\xi)$, giving the first inclusion.
For the second inclusion let $J$ be the inverse image of $I$ under the renaming homomorphism from the parameter polynomial ring. Every bounded relation of $\eta$ at size $s$ belongs to $J$ by construction of $I$. Since $I_k(\eta)$ is generated by these bounded relations (the given bounded-tuple hypothesis), $I_k(\eta)\subseteq J$. This is what allows the minimal-prime lemma to use all parameter relations, even though the generators of $I$ contain only the bounded ones.
For the third condition, $I\subseteq I_k(\eta,x)$ implies that every row of $x$ solves the defining fibre equations, because the renamed equations are elements of $I$. The universal relation property of the chosen array then gives $I_k(\eta,\xi)\subseteq I_k(\eta,x)$. All the hypotheses of the qualitative minimal-prime argument now hold.
The size assertion for $I$ is a different step: the two renamings are injective, the original polynomials have size $s$, and the total number of variables is at most $s+C_1(s)s$. The budget $g_0$ in the assembly accommodates these counts. The bounded-minimal-prime input applied in line 63 now shows that the full ideal $I_k(\eta,\xi)$ is generated by its members of size $U(25,g_0)$. It is this bound that is used in the construction of the next model, not a bound on the number of equations initially chosen.

#### How polynomial vanishing over the enlarged coefficient field is transferred

Here $k$ is algebraically closed of characteristic zero, $K$ is a field over $k$, $F$ is an algebraically closed extension of $k$, and $j:K\to L$ is a $k$-embedding into a field over $F$ with compatible scalar maps. In [P.M69660 58–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L58-L80), the lemma `w910061` assumes that every $k$-linearly independent family in $K$ remains $F$-linearly independent after applying $j$. Given tuples $z\in K^\sigma$, $x\in F^\sigma$ with $I_k(z)\subseteq I_k(x)$, it proves
$
P(j(z))=0\ \Longrightarrow\ P(x)=0\qquad(P\in F[X_\sigma]).
$
The larger coefficient field in this implication is essential: the ideal inclusion alone only refers to polynomials over $k$.

**First extend a linear map over the small field.** Let $e_z:k[X_\sigma]\to K$ and $e_x:k[X_\sigma]\to F$ be the evaluation maps. The inclusion of kernels induces a $k$-linear map from the quotient by $\ker e_z$ to $F$. The quotient-to-range linear equivalence for $e_z$ identifies this with a map on $\operatorname{im}e_z$. Extend it to a $k$-linear map $\ell:K\to F$ using the vector-space extension theorem. Its defining property is
$
\ell(e_z(Q))=e_x(Q)\qquad(Q\in k[X_\sigma]).
$
This extension need not be multiplicative on $K$, and is not being used as a field specialization.

**Then extend over the larger field.** Choose a $k$-basis $(b_i)_{i\in J}$ of $K$. By the independence hypothesis, the linear-combination map $\lambda:F^{(J)}\to L$ with $\lambda(e_i)=j(b_i)$ is injective. The linear-map left-inverse theorem supplies an $F$-linear $r:L\to F^{(J)}$ with $r\lambda=\mathrm{id}$. Compose it with the linear-combination map on the values $\ell(b_i)$ to obtain
$
\Lambda:L\longrightarrow F,\qquad
\Lambda=\bigl((c_i)\longmapsto\sum_i c_i\ell(b_i)\bigr)\circ r.
$
Both sums represented by finitely supported coefficient families are finite, even if the basis is infinite. On each $b_i$ one has $\Lambda(j(b_i))=\ell(b_i)$ by the left-inverse identity; equality on the basis makes this true for every element of $K$.
For a monomial with exponent vector $\alpha$ and coefficient $c\in F$,
$
(c X^\alpha)(j(z))=c\,j(z^\alpha).
$
Apply $F$-linearity of $\Lambda$ and the defining property of $\ell$ on the monomial of coefficient one over $k$. This gives $c x^\alpha$. Additivity extends the identity to every polynomial over $F$, so $\Lambda(P(j(z)))=P(x)$. The claimed implication follows by evaluating at zero. See [reading linear evaluation transfer](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L63-L85).

**The converse with all specializations.** In [P.M69660 103–114](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L103-L114), `up` first uses the existence clause of the base-change input to obtain $L,j$ and the boundary condition on $j$. Because $k$ is algebraically closed, every element of $K$ algebraic over $k$ belongs to the image of $k$ (P.M69660 18–19); thus the relative-algebraic-closure hypothesis of the independence clause of that input holds. The latter supplies precisely the linear independence used above.
It follows that $j$ preserves algebraic independence after changing scalars to $F$. Indeed if $z$ is independent over $k$, its evaluation ideal over $k$ is zero. For a polynomial $P$ over $F$ vanishing at $j(z)$, the linear evaluation transfer now gives $P(x)=0$ for every tuple $x$ over $F$. Since $F$ is infinite, polynomial extensionality gives $P=0$.
For a finite tuple $z$, the other conclusion of `up` is
$
P(j(z))=0\iff
\forall x\in F^\sigma,\ I_k(z)\subseteq I_k(x)\ \Longrightarrow\ P(x)=0.
$
The forward direction is the linear evaluation transfer. For the reverse, form the ideal $J$ generated in $F[X_\sigma]$ by the images of $I_k(z)$ under coefficient extension. Its zero locus in $F$ consists exactly of the $x$ satisfying the indicated inclusion over $k$: one direction uses membership of the generators and the other uses that evaluation vanishes on the ideal they generate. The assumed vanishing of $P$ on this zero locus implies $P\in\sqrt J$ by the Nullstellensatz.
The evaluation identity P.M69660 81–82 puts $J$ in the prime ideal $I_F(j(z))$, since every original relation stays zero after applying $j$. Hence $\sqrt J\subseteq I_F(j(z))$, proving the reverse implication. This does not require $J$ itself to be prime or to equal the larger evaluation ideal. Compare [reading `up`](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L108-L119).

**The finitely generated field and the nonconstant witness.** Before using `up`, P.M14100 58 applies [P.M69660 50–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L50-L56). For $\zeta=(\eta,\xi)$ set $K_0=k(\zeta)$ in the original ambient field, and take the same coordinates as elements of this subfield. Their evaluation ideal agrees with $I_k(\zeta)$ because the inclusion of $K_0$ is injective and commutes with evaluation. The original subfield $W$ is contained in $K_0$, giving its specified embedding $i$. Since $W$ is not the bottom field, choose $u\in W$ outside the bottom field of the ambient extension. If $i(u)$ were an image of an element of $k$ in $K_0$, applying the inclusion into the ambient field would contradict that choice. Thus $i(u)$ is nonconstant in $K_0$. The tuple $z$ generates $K_0$, so finiteness of its index set proves finite generation for the application of `up`. No change of the evaluation ideal occurs in this construction.

**Use the generic evaluation test for the new model.** P.M14100 64–79 replaces the index set of $z$ by $\operatorname{Fin}(|\sigma|)$ via the finite-type equivalence $e$. In the new fibre the parameter set is empty and the defining equations are exactly the size-$U(25,g_0)$ relations of $z$, renamed by $e$ and the inclusion into the point block. A point $x$ of this fibre satisfies every such renamed relation. Pulling it back along $e$, the bounded-generation result for $I_k(z)$ implies that all relations of $z$ vanish at the pulled-back tuple. Conversely the full ideal inclusion implies each defining equation vanishes, by the renaming evaluation identity. The two directions establish the hypothesis required by the bounded-subfield presentation theorem:
$
P(j(z\circ e^{-1}))=0
\iff P(x)=0\text{ for every point }x\text{ of the new fibre}.
$
Here $P$ has coefficients in the larger field $F$ and the equivalence is the application of `up` just proved. In particular the defining equations are not being declared to generate the full larger-field evaluation kernel without proof. The general-type subfield to be parametrized is $F(j(i(W)))$, obtained by the supplied general-type base-change theorem. The generation equality for $z$ and the inclusion $i(W)\subseteq K_0$ verify containment in the field generated by the new generic tuple. This is why the bounded-subfield theorem applies with no parameters at this stage.

#### Descending the bounded ratio presentation and its nontriviality

The coefficient replacement at P.M14100 80–86 invokes two different lemmas from P.M69660. Neither requires that the entire enlarged field be algebraic over the algebraic-number coefficient field. Only the particular coefficients in the chosen bounded presentation have that property.

**The empty-parameter coefficient condition.** Write $k=\overline{\mathbb Q}$ and let $F$ denote the larger algebraically closed field in P.M14100. In [P.M69660 120–135](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L120-L135), original `v485831`, the distinguished coordinate is indexed by $\operatorname{Option}(\varnothing)$, which is a singleton. A bounded witness for the algebraicity of a coefficient $a\in F$ consists of a polynomial $P$ over $k$ of size $g$ whose evaluation at $a$ is zero, together with $a'$ at which its evaluation is nonzero. Sending the unique variable to the indeterminate of a univariate polynomial gives $p\in k[T]$ satisfying $p(a)=0$ and $p(a')\ne0$. In particular $p\ne0$, so $a$ is algebraic over $k$. Since $k$ is algebraically closed, the constant-lift lemma gives $c\in k$ with image $a$.
The source also needs a bound on $c$, not just its existence. Rename $P$ along the injective map $\operatorname{Option}(\varnothing)\to\operatorname{Unit}$. This preserves the size bound, and the renamed polynomial is nonzero because evaluation at $a'$ was nonzero. Evaluation at $c$ is zero: after embedding into $F$ this is the original vanishing at $a$, and the embedding is injective. The nonzero-relation clause of the polynomial-closure input gives the exceptional-number bound at $U(1,g)$ for $c$. This proves exactly the coefficient assertion used in the empty-parameter model.

**Lift a whole polynomial without increasing the degree.** For [P.M69660 136–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L136-L147), suppose $a$ is a polynomial over $F$ of total degree at most $g$, and each coefficient has an exceptional-number lift $c_\alpha$ of size $g$. Define
$
b=\sum_{\alpha\in\operatorname{supp}a}c_\alpha X^\alpha\in k[X].
$
Coefficient extension sends $b$ to $a$ by the expansion of a polynomial as its finite sum of monomials. Injectivity of coefficient extension implies equality of supports, hence equality of total degrees. For every exponent, including those outside the support, the coefficient of $b$ is the chosen $c_\alpha$: both have the same image in $F$, and the embedding is injective. Thus $b$ has the required bounded-coefficient predicate at $g$. See [reading coefficient lift](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L125-L152).
In the assembly the coefficient size furnished by the bounded-subfield theorem is $C_2(U(25,g_0))+U(25,g_0)$ after increasing the budget to include the variable count. The preceding exceptional-number step increases this by one application of $U$. The lifted polynomials consequently have size at most $g_2$. The variable equivalence used to replace the finite index set by $\operatorname{Fin}(|\sigma|)$ is inverted when renaming these lifted polynomials back. This is the precise sequence of maps underlying the identity
$
a_o(j(z\circ e^{-1}))=j((\operatorname{rename}_{e^{-1}} b_o)(z)).
$
In particular nonvanishing of the original denominator implies nonvanishing of its lift at $z$; the equality of fields generated by ratios then follows from compatibility of $j$ with division.

**Descend general type of the field generated by the ratios.** The theorem [P.M69660 84–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L84-L100), original `v037707`, starts from general type of $F(j(w))$, preservation of algebraic independence by $j$, and a nonconstant $u\in K_0$ with $j(u)\in F(j(w))$. Let $W_0=k(w)$ inside $K_0$. The field $F(j(w))$ equals $F(j(W_0))$ by the image-of-adjoin lemma. Restrict $j$ to the embedding of $W_0$ into this latter field. It is finitely generated over $k$ because the tuple $w$ is finite.
Choose a transcendence basis of $W_0/k$. Its image under the restricted embedding is independent over $F$. It also algebraically generates $F(j(W_0))$ over $F$, since all images of elements of $W_0$ are algebraic over the field generated by the basis images and $F$. Thus the relative transcendence degrees agree. The general-type descent input applies to this embedding, with the generation equality and the relative transcendence-degree equality as separate hypotheses. This proves general type of $W_0/k$.

The second assertion of `v037707` is that $W_0\ne k$. If $W_0$ were the bottom field, then $F(j(W_0))$ would also be the bottom field over $F$, and $j(u)$ would belong to the image of $F$. But $u$ is not in the image of the algebraically closed field $k$. Hence $u$ is transcendental over $k$. Apply preservation of algebraic independence to the singleton tuple with entry $u$: its image is transcendental over $F$, contradicting $j(u)\in F$. This argument avoids claiming that the equality of generated fields after scalar extension implies equality of the two original subfields. Compare [reading descent and nontriviality](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L89-L105).

#### How the final separator uses only bounded agreement

The argument in [P.M69660 148–182](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L148-L182), original `fin`, starts with $k=\overline{\mathbb Q}$, an ideal $I$ generated by polynomials of size $g$, and a tuple $z$ with $\mathfrak p=I_k(z)$ a minimal prime over $I$. Here the coefficients of the ratio numerators and denominator belong to a specified intermediate field $E$ of $k/\mathbb Q$; this is the field in which the exceptional points are required to lie. Write
$
d=a_{\mathrm{none}},\quad b_i=a_{\mathrm{some}(i)},\qquad
d(z)\ne0,\quad d(z)w_i=b_i(z).
$
Every $a_o$ has size $g$. The lattice-model polynomial $Q$ has size $g$, satisfies $Q(w)\ne0$, and vanishes on every tuple $v$ over $E$ with $I_k(w)\subseteq I_k(v)$. The goal is a polynomial on the original $z$ variables, rather than on the ratio variables, which vanishes on all points over $E$ annihilating $I$ and is nonzero at $z$.

**Bound the joint evaluation ideal.** The bounded-minimal-prime input gives generation of $\mathfrak p$ by its polynomials of size $U(25,g)$. Regard each coordinate of $(z,w)$ as a bounded rational expression in $z$. For a coordinate $z_j$, use numerator $X_j$ and denominator $1$. For a coordinate $w_i$, use $b_i$ and $d$, with the nonzero-denominator and cross-multiplication conditions above. All those expressions satisfy the size condition at $U(25,g)$. Apply the first clause of the bounded-tuple/ideal input at that size: the resulting tuple is bounded at $U(35,U(25,g))=U(60,g)$, so
$
I_k(z,w)=\langle A\in I_k(z,w):\operatorname{size}(A)\le U(60,g)\rangle.
$
This is the full joint ideal, not merely the ideal generated by the ratio equations. The variable-count hypothesis of `fin` is $|\sigma|+|\sigma\sqcup\mu|\le g$ and the lower bound $2\le g$ is used throughout the application of the closure inputs.

**Construct the polynomial before considering a candidate point.** Use the prime-ideal divisibility clause of the closure input on $\mathfrak p$ with budget $U(69,g)$. It supplies $P\notin\mathfrak p$ of size $U(71,g)$ such that every size-$U(69,g)$ polynomial outside $\mathfrak p$ divides $P$. This is a finite-product type separator built from all the relevant nonrelations; no choice of a candidate $y$ is involved in it.
Now suppose $y$ is a tuple over $E$ with $I\subseteq I_k(y)$ but $P(y)\ne0$. If a polynomial $A$ of size $U(69,g)$ vanished at $y$ and did not belong to $\mathfrak p$, the divisibility conclusion would give $P=AB$ for some $B$. Evaluation at $y$ would then give $P(y)=0$, a contradiction. Thus every such bounded relation of $y$ belongs to $\mathfrak p$.

**Obtain one full inclusion by minimality.** The ideal $I_k(y)$ is prime, so choose $\mathfrak q\in I.\operatorname{minimalPrimes}$ with $\mathfrak q\subseteq I_k(y)$. The same minimal-prime bound used above says that $\mathfrak q$ is generated by its size-$U(25,g)$ members. Each such generator vanishes at $y$ and can be viewed as a polynomial of size $U(69,g)$. The preceding divisibility argument puts it in $\mathfrak p$. Hence $\mathfrak q\subseteq\mathfrak p$. Minimality of $\mathfrak p$ over $I$ forces $\mathfrak q=\mathfrak p$.
Consequently $\mathfrak p\subseteq I_k(y)$. Combined with the bounded reverse implication, this shows that $z$ and $y$ agree on vanishing of every polynomial at size $U(69,g)$. It is important that the source does not deduce equality of the full ideals $I_k(y)$ and $\mathfrak p$. The only full inclusion needed is the one from $\mathfrak p$ to $I_k(y)$.

**Extend the bounded equivalence, then recover the ratios.** The equivalence-extension input at size $U(60,g)$ needs initial agreement at $U(9,U(60,g))=U(69,g)$. The condition just proved is precisely this input. It gives a tuple $w'$ over $k$ such that $(y,w')$ and $(z,w)$ agree on vanishing at size $U(60,g)$. By bounded generation of the joint ideal, this entails
$
I_k(z,w)\subseteq I_k(y,w').
$
The inclusion applies in particular to the polynomial
$
\operatorname{rename}_{\mathrm{inl}}(d)X_{\mathrm{inr}(i)}
-\operatorname{rename}_{\mathrm{inl}}(b_i),
$
which belongs to $I_k(z,w)$ by the assumed ratio identity. The denominator satisfies $d(y)\ne0$ by the original bounded equivalence of $z,y$, because $d$ has size at most $g$ and $d(z)\ne0$. Thus the transported equation determines each new coordinate:
$
w'_i=b_i(y)/d(y).
$
All coefficients of $a_o$ and all coordinates of $y$ belong to $E$, so every polynomial evaluation $a_o(y)$ belongs to $E$, and division by the nonzero denominator gives $w'_i\in E$. This conclusion is not part of the equivalence-extension theorem. It follows afterward from the ratio equations and the prescribed coefficient field.

**Apply the lattice obstruction and reflect its vanishing.** Restrict the full joint ideal inclusion to the ratio block to get $I_k(w)\subseteq I_k(w')$. By the assumed vanishing condition for $Q$, one has $Q(w')=0$. Rename $Q$ into the joint variables along the inclusion of the ratio block. Its size is at most $U(60,g)$: the original size is at most $g$, and the bounded renaming lemma applies with the given variable count. The bounded equivalence of $(y,w')$ and $(z,w)$ therefore reflects this vanishing back to the original tuple, so $Q(w)=0$. This contradicts the nonvanishing hypothesis. No full reverse inclusion of joint ideals was used.
We conclude that the single previously chosen $P$ vanishes at every admissible $y$ over $E$. Its nonvanishing at $z$ and size at most $U(71,g)$ were built into its construction. In P.M14100 94–100 instantiate $g=g_4$ and $E$ with the exceptional field of the lattice input at $U(35,g_2)$. The coefficients of the lifted ratios have the exceptional-number bound $g_2$ and therefore lie in that field by the stated inclusion. The same field contains the rational numbers. Thus the ideal inclusion established for each rational parameter/point array suffices for the vanishing conclusion. Equality of the original evaluation ideal with $I_k(z)$ gives nonvanishing at the original generic array.
See [reading `fin`](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L153-L187) and the [assembly](../Edition/P/UniformPoints/L/LatticeModelPointBoundAssembly.lean#L85-L105). The two bounded inputs used here are `tupleAndIdealClosureBounds` and `equivalenceExtension` in the [reading framework](../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L42-L60); their budgets are distinct from the ordinary total-degree bound.

#### The bounded prime-witness theorem behind the separator

The three clauses of the tuple-and-ideal closure theorem used in the preceding argument are supplied by [P.M53478 123–138](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L123-L138), original `w592177`. Its inputs are the prime-witness theorem, bounds for fibre ideals, extension of bounded equivalence, realization of prime ideals in a common field, and the polynomial-closure estimates. We follow the clauses concerning bounded rational expressions, minimal primes and common multiples. The other two clauses, concerning degree-generated ideals under coordinate restriction and transcendental adjunction, are not invoked by P.M69660 148–182.

**Contraction of an extended ideal.** In [P.M58764 11–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58764.lean#L11-L44), original `w583878`, let $k\subseteq L$ be fields, let $J\subseteq k[X]$ be an ideal, and denote coefficient extension by $\iota:k[X]\to L[X]$. The theorem establishes
$
\iota(P)\in\langle\iota(J)\rangle_{L[X]}
\quad\Longrightarrow\quad P\in J.
$
For this purpose choose a $k$-linear left inverse $\ell:L\to k$ of the scalar embedding, and define
$
r(f)=\sum_{m\in\operatorname{supp}f}\ell(f_m)X^m.
$
For an exponent outside the support the formula for its coefficient still holds, since $\ell(0)=0$. Coefficientwise additivity makes $r$ additive. Crucially, the source proves the mixed product rule
$
r(A\iota(Q))=r(A)Q
\qquad(A\in L[X],\ Q\in k[X]).
$
Indeed, the coefficient at $m$ on the left is the image under $\ell$ of a sum of products $A_i\iota(Q_j)$ for $i+j=m$. Linearity over $k$ moves each $Q_j$ outside $\ell$, giving exactly the coefficient on the right. The rule does not assert $r(AB)=r(A)r(B)$ for arbitrary polynomials over $L$.

For $f\in\langle\iota(J)\rangle$, prove the stronger claim $r(Af)\in J$ for every multiplier $A\in L[X]$. For a generator $f=\iota(Q)$ with $Q\in J$, this is the mixed product rule followed by ideal closure under multiplication. The zero case is immediate. For sums, distribute $A$ and use additivity of $r$ and closure of $J$ under addition. For multiplication by $B\in L[X]$, absorb $B$ into the arbitrary multiplier by associativity and use the induction hypothesis. These are the cases of the ideal-span induction in lines 29–42. Finally take $A=1$, $f=\iota(P)$: the left inverse property gives $r(\iota(P))=P$ coefficientwise. This proves the contraction assertion without assuming a field retraction.

**Choose a bounded prime in the larger algebraically closed field.** In [P.M58764 46–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58764.lean#L46-L79), original `w435437`, the coefficient field is $k=\overline{\mathbb Q}$. A set $S$ of tuples in an extension $K/k$ is invariant under equality of the size-$g$ vanishing tests (the section-defect predicate), and $z\in S$. Embed $K$ over $k$ into an uncountable algebraically closed field $L$ by the common-field input. In $L^\sigma$ consider the set
$
A=\{x:\operatorname{Condition}_g(x,z)\},
$
where $z$ is evaluated in $K$ and $x$ in $L$. The source treats this as a section in variables $\operatorname{Empty}\sqcup\sigma$. Agreement at size $g+1$ on that index set entails agreement at size $g$ on $\sigma$: rename each test by the injection of the point variables, and use the size-preserving renaming at the enlarged budget. Transitivity of bounded equivalence now proves invariance of the empty-parameter section at size $g+1$.
The fibre-ideal bound for an empty parameter type supplies, for each minimal prime $\mathfrak q$ of $I_L(A)$, the generation equality
$
\mathfrak q=
\langle\iota(Q):\iota(Q)\in\mathfrak q,\
                 \operatorname{size}(Q)\le U(15,g+1)\rangle.
$
Since the image of $z$ belongs to $A$, $I_L(A)$ is contained in its evaluation ideal over $L$. This latter ideal is prime. Choose a minimal prime $\mathfrak q$ below it and set $\mathfrak p=\iota^{-1}(\mathfrak q)$. Contraction of a prime is prime. Moreover $\mathfrak p\subseteq I_k(z)$, since evaluation after embedding commutes with coefficient extension and the embedding is injective.

Let $J$ be the ideal over $k$ generated by the size-$U(15,g+1)$ elements of $\mathfrak p$. Each generator of the displayed ideal over $L$ comes from $J$, so for every $P\in\mathfrak p$ one has $\iota(P)\in\langle\iota(J)\rangle$. The preceding contraction lemma yields $P\in J$. Conversely $J\subseteq\mathfrak p$ by construction. Thus $\mathfrak p$ is generated by its bounded members. The proof enlarges the budget from $U(15,g+1)$ to $U(20,g)$ using $g+1\le U(1,g)$ and the composition and monotonicity rules. This is the prime-witness bound; the enlargement does not involve the size of the ambient field.

**Why this prime controls membership in the original invariant set.** Suppose a tuple $z'$ over $K$ satisfies the framework condition at size $g$ for $\mathfrak p$. That condition has two parts: $\mathfrak p\subseteq I_k(z')$ and every size-$g$ relation at $z'$ belongs to $\mathfrak p$.
For a size-$g$ polynomial $P$ with $P(z)=0$, every $x\in A$ satisfies $P(x)=0$ by its defining equivalence. Therefore $\iota(P)\in I_L(A)\subseteq\mathfrak q$, hence $P\in\mathfrak p$ and $P(z')=0$. Conversely, $P(z')=0$ implies $P\in\mathfrak p\subseteq I_k(z)$. So $z'$ and $z$ agree on all the size-$g$ tests, and the section-defect hypothesis for $S$ gives $z'\in S$. In particular the new bounded prime supplies an implication into $S$; the theorem does not assert that every point of $V(\mathfrak p)$ belongs to $S$.
See [reading prime-witness theorem](../Edition/P/AdditionalResults/B/BoundedPrimeWitnessesForInvariantSets.lean#L16-L84). This is the earlier theorem called by the maximal-defect argument below.

#### Why the two closure budgets are sufficient

**Turn a maximal specialization condition into bounded generation.** In [P.M53478 32–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L32-L38), original `v540313`, suppose every prime ideal over $k$ in the given variable set is realized by a tuple in the ambient field. Let $z$ lie in a size-$g$ invariant set $S$ and assume that
$
z'\in S,\ I_k(z')\subseteq I_k(z)
\ \Longrightarrow\ I_k(z)\subseteq I_k(z').
$
The prime-witness theorem just proved gives a prime $\mathfrak p\subseteq I_k(z)$ generated in size $U(20,g)$. Realize $\mathfrak p=I_k(z')$. Since the framework condition for a tuple relative to its own ideal is automatic, the membership conclusion of the prime-witness theorem yields $z'\in S$. The maximal-specialization hypothesis then gives $I_k(z)\subseteq\mathfrak p$, so equality holds. This proves bounded generation of $I_k(z)$ at $U(20,g)$.

For the minimal-prime clause of P.M53478 129–131 let $I$ be generated in size $g$ and $\mathfrak p$ a minimal prime over it. Embed the coefficient field and the ambient field into the common algebraically closed field $L$ with prime realization, and realize $\mathfrak p=I_k(z)$. Take
$
S=\{x\in L^\sigma:I\subseteq I_k(x)\}.
$
Agreement on size-$g$ vanishing tests preserves membership in this set because the bounded generators of $I$ vanish on it. If $I_k(z')\subseteq I_k(z)$ for $z'\in S$, then $I\subseteq I_k(z')\subseteq\mathfrak p$ and $I_k(z')$ is prime. Minimality of $\mathfrak p$ gives equality. Thus the hypothesis of the maximal-defect lemma holds and gives generation at $U(20,g)$. The source increases this to $U(25,g)$ in the exported clause. It is this clause that is used twice in P.M69660 157 and 169: for the original prime and for the candidate prime below $I_k(y)$.

**A projected set encoding rational expressions.** For the first closure clause let $a\in K^\sigma$ have bounded defect tuple at $g$ and $b\in K^\kappa$. For every coordinate of $b$ choose polynomials $p_l,q_l$ of size $g$ with
$
q_l(a)\ne0,\qquad q_l(a)b_l=p_l(a).
$
Assume $|\sigma|+|\kappa|\le g$, as required by the input. The proof of [P.M53478 48–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L48-L82) (original `w373349`) uses a common algebraically closed extension $j:K\to L$ with prime realization. Embedding preserves every evaluation kernel over $k$, by the identity $P(j(z))=j(P(z))$.
Define the relation on a potential image tuple $w$ and a source tuple $z$ over $L$ by
$
R(w,z):\quad I_k(a)\subseteq I_k(z),\qquad
q_l(z)\ne0,\quad q_l(z)w_l=p_l(z)\quad(l\in\kappa).
$
This relation is invariant under agreement at size $U(3,g)$ on the joined variables $(w,z)$. For the ideal inclusion it suffices to preserve the vanishing of the size-$g$ generators of $I_k(a)$: renamed into the $z$ block they have size at most $U(1,g)$. For the denominator condition use the very same renaming and reflect vanishing in the reverse direction.
For each ratio equality the relevant joint polynomial is
$
X_{\mathrm{inl}(l)}\operatorname{rename}_{\mathrm{inr}}q_l
   -\operatorname{rename}_{\mathrm{inr}}p_l.
$
The two-factor sum and product bounds of P.M53478 27–31 are obtained from the finite-sum/product input with a family indexed by $\operatorname{Fin}(2)$. Both renamed polynomials and the coordinate polynomial fit the first budget $U(1,g)$. Apply the product bound to the first term and to the second term with coefficient $-1$, then the sum bound. The resulting size is at most $U(3,g)$, with the variable count plus two absorbed using $g+65536\le U(1,g)$. This proves that agreement at the stated size preserves the equality.
Now project onto the $w$ variables. The general projection lemma P.M53478 45–47 applies the equivalence-extension input with base tuple $w$ and extra tuple $z$. If $w,w'$ agree at $U(9,U(3,g))=U(12,g)$ and $z$ witnesses $R(w,z)$, it supplies $z'$ with the joint agreement at $U(3,g)$, hence $R(w',z')$. Thus the set
$
B=\{w:\exists z,\ R(w,z)\}
$
has section-defect bound $U(12,g)$. This step uses a field in which the equivalence-extension input applies, which is why the common algebraically closed extension was chosen.

**Clear denominators for arbitrary relations, without a size bound on them.** The tuple $j(b)$ lies in $B$ with witness $j(a)$. To apply the maximal-defect lemma to this point, it is enough to prove the stronger assertion that $I_k(j(b))\subseteq I_k(w)$ for every $w\in B$.
Take an arbitrary polynomial $P$ in the image variables, not necessarily bounded. The lemma [P.M53478 12–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M53478.lean#L12-L25), original `w029846`, constructs polynomials $D,Q$ in the source variables so that for every field and tuples obeying the ratio equations,
$
D(z)\ne0,\qquad D(z)P(w)=Q(z).
$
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
$
g+|F|\le |T|\le n.
$
The product $P=\prod_{f\in F}f$ belongs to $M$. Any nonzero polynomial $Q\in T\cap M$ either occurs as a factor in this product, or belongs to $Z$. In the latter case it is a nonzero constant over a field and thus a unit, so it divides the product as well. This argument does not include zero among the required divisors. For $M$ the complement of a prime it is already excluded by the ideal property.
Apply this lemma with $T$ the size-$g$ polynomials and $n=U(1,g)$. The small constants belong to $T$ by the bounded-number predicate for integer coefficients and the constant-polynomial bound. Each retained factor still has size $g$, hence size $U(1,g)$. Since $|\sigma|\le g$, the inequality $|\sigma|+|F|\le U(1,g)$ permits the finite-product estimate at $U(1,g)$, giving size $U(2,g)$ for $P$. This proves `all`; its divisibility conclusion is independent of the later candidate tuple.
Taking $M$ to be the prime complement proves exactly the third clause of the tuple-and-ideal closure input that is needed for the separator. The homogeneous variant in lines 134–138 takes instead the submonoid of homogeneous polynomials outside the prime: products remain homogeneous with degrees added, and $1$ is homogeneous of degree zero. It is not needed for P.M69660, which uses the unrestricted variant. See [reading common-multiple proof](../Edition/P/AdditionalResults/C/ClosureBoundsForTuplesAndIdeals.lean#L45-L49) and [reading finite-product lemma](../Edition/P/AdditionalResults/P/PolynomialProjectionAndKernelDescent.lean#L25-L38).

#### The final indexed growth estimate for the lattice obstruction

The numerical part of P.M14100 uses [P.M69660 184–198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L184-L198), original `w375114`. Here the predicates on $C_1,C_2,C_3$ bound their values at every natural-number input, by $\operatorname{ackIterate}(8,100,-)$, $\operatorname{ackIterate}(7,100^4,-)$ and $\operatorname{ackIterate}(19,100^2,-)$ respectively. The uniform growth bound is $U(i,x)\le\operatorname{ackIterate}(7,21i,x)$.
For clarity set $A(j,x)=\operatorname{ackIterate}(19,j,x)$ and use $\operatorname{Control}_{19}(j,s,x)$ for the source's relation $x\le A(j,s)$. The proof chooses the three budgets of the main assembly by equality and names the additional intermediates
$
g_1=U(25,g_0),\qquad g_3=U(35,g_2).
$
The growth computation is not a comparison of $C_i$ with one another. At each call the pointwise bound is evaluated at its actual input, whose own indexed bound has already been established.
- Line 188 promotes the level-8 estimate for $C_1(s)$ to level 19 at index $100$.
- Line 189 combines this with the index-zero bound for $s$ and the indexed multiplication, addition and successor estimates. It gives $\operatorname{Control}_{19}(105,s,3(s+C_1(s)s)+C_1(s)+4)$, i.e. the bound for $g_0$.
- Line 191 composes the estimate for $U(25,g_0)$, of iteration index $21\cdot25=525$ at level 7, with the bound for $g_0$. The result is enlarged to $\operatorname{Control}_{19}(1000,s,g_1)$.
- Line 193 bounds the constant $100^4$ at index $2$, using the indexed power rule. In line 194 this is used as the bound on an iteration index in the lower-level iteration estimate for $C_2(g_1)$. Promoting level 7 to level 18, and then using the level-19 rule for iteration counts, gives $\operatorname{Control}_{19}(1002,s,C_2(g_1))$.
- Line 195 first bounds $C_2(g_1)+g_1$ by indexed addition. It then composes the pointwise estimates for $U(1,-)$ and $U(35,-)$ with that bound and enlarges the resulting index to $2000$. This proves $\operatorname{Control}_{19}(2000,s,g_3)$, where $g_2=U(1,C_2(g_1)+g_1)$.
- Line 197 composes the bound for $C_3(g_3)$ at index $100^2=10000$ with the index $2000$ bound for $g_3$. This gives $\operatorname{Control}_{19}(12000,s,C_3(g_3))$.
- Finally $g_4=C_3(g_3)+g_3$. Indexed addition and the bound for $U(71,-)$ with index $21\cdot71=1491$ at level 7 give the conclusion after increasing the index to $100^3$.

The separate variable-count estimate in P.M14100 32–38 uses $n\le C_1(s)$ and $N\le s$ to get $|\sigma|\le s+C_1(s)s$ for the combined parameter and row type. The next presentation has $|\sigma|+1$ ratio slots. The budget $g_0=3(s+C_1(s)s)+C_1(s)+4$ accommodates the counts needed for renaming and the subsequent tuple-and-ideal closure calls. The inequalities $g_0\le U(25,g_0)\le g_2\le U(35,g_2)\le g_4\le U(71,g_4)$ follow from the definitions and the lower bound for $U$. They allow the final number of rows, already at most $C_1(s)\le g_0$, to share the same bound as the polynomial size. This establishes both bound clauses in `PolynomialObstructionOnFiberPower`, not merely the estimate for total degree. See [reading indexed growth argument](../Edition/P/UniformPoints/D/DefectIdealsAndBoundedVanishing.lean#L189-L203).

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
