module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.GPTDirect.Support
public import Novikov.GPTDirect.Factorization
public import Novikov.GPTDirect.Coordinates
public import Novikov.GPTDirect.Descent

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "Appendix: Direct descent by coefficients" =>
%%%
tag := "sec:direct_descent"
%%%

Here is a second proof of the constant-descent equivalence in
{bpref "thm:novikov_descent_equivalence"}[]. We keep the commutative ring $`A` and the additive
submonoid $`\Gamma\subseteq\mathbb{R}` fixed throughout. The idea is to take the coefficient of
$`y^0` in the cocycle identity

$$`D(x,z)=D(y,z)D(x,y).`

For each $`a,c`, only finitely many terms contribute to $`x^a y^0 z^c` on the right by
Novikov finiteness. We need more: a _single finite set_ of middle exponents that works
for all $`a,c`. The cocycle itself supplies this uniform bound. It lets us construct a finite
dual system of fixed sections without passing to fields or using isocrystals.

# The cocycle matrix

Put $`R=A((t^\Gamma))` and let $`M\in\mathsf{NovDD}(A,\Gamma)`. Over the two-variable ring
write $`M_x,M_y` for the two pullbacks and $`\varphi_{xy}\colon M_x\xrightarrow{\sim}M_y`
for the descent isomorphism. Write $`m(x)` for the pullback of $`m\in M` to $`M_x`, and put
$`\delta_{xy}m=\varphi_{xy}(m(x))`. Thus $`m` is fixed if $`\delta_{xy}m=m(y)`.

Since $`M` is finite projective over $`R`, choose a finite dual system $`(e_j,\ell_j)_{j\in J}`:
each $`\ell_j\colon M\to R` is linear and $`m=\sum_j\ell_j(m)e_j`. Set

$$`F_i(m;x,y)=\ell_i(y)(\delta_{xy}m),\qquad D_{ij}(x,y)=F_i(e_j;x,y).`

Expand $`\delta_{xy}m=\sum_k F_k(m;x,y)e_k(y)` and apply $`\varphi_{yz}`. By the cocycle
identity, the result is $`\delta_{xz}m`. Taking the $`i`-th coordinate gives

$$`F_i(m;x,z)=\sum_k D_{ik}(y,z)F_k(m;x,y).`

Taking $`m=e_j` gives the matrix identity above. The $`e_j` need not be a basis, and we
will not assume that $`D` is invertible as a matrix.

# Finitely many middle exponents

:::lem "lem:direct_middle_pairs"
%%%
lean := [Novikov.GPTDirect.exists_middle_pairs]
uses := ["def:novikov_series", "def:novikov_multiplication"]
%%%
*(Support of a cocycle matrix)*

Let $`T\subseteq\Gamma^2` be the union of the supports of the entries of a finite square
matrix satisfying $`D(x,z)=D(y,z)D(x,y)`. Both coordinate projections of $`T` are
Novikov-finite. In particular the set

$$`W=\{(b,d)\in\operatorname{pr}_2(T)\times\operatorname{pr}_1(T)\mid b+d=0\}`

is finite.
:::

:::proof "lem:direct_middle_pairs"
For each $`(a,c)\in T`, compare the coefficient of $`x^a y^0 z^c` in an entry of the cocycle
identity where the left side has nonzero coefficient. At least one summand on the right
is nonzero. Thus there exist $`b,d\in\Gamma` with

$$`(a,b)\in T,\qquad (d,c)\in T,\qquad b+d=0.`

This implication is valid even when $`A` has zero divisors.

Every positive linear weight has finite sublevel sets on $`T`, a finite union of Novikov
supports. Choose a lower bound $`C` for $`2u+v` on $`(u,v)\in T`. For each first coordinate
$`a` that occurs, let $`m` be the least second coordinate above $`a`; it exists by finiteness
for the weight $`u+v`. Apply the preceding observation to $`(a,m)`. Since $`(a,b)\in T` we
have $`b\ge m`, while $`(d,m)\in T` gives

$$`C\le 2d+m=m-2b\le -m.`

Hence every $`a<B` in the first projection is witnessed by a point $`(a,m)\in T` with
$`a+m<B-C`. There are only finitely many such points. Interchanging the coordinates preserves
the observation above, so the second projection is Novikov-finite as well.

Each projection is now bounded below. On $`W` each coordinate is therefore bounded above
by the negative of a lower bound for the other, proving finiteness.
:::

:::lem "lem:direct_factorization"
%%%
lean := [Novikov.GPTDirect.factor_cocycle]
uses := ["lem:direct_middle_pairs", "def:novikov_multiplication"]
%%%
*(Finite factorization)*

Write $`[y^b]` for extraction of the coefficient of $`y^b`, leaving the other variables free.
With $`W` as above, each entry factors as a finite sum of products of one-variable series:

$$`D_{ij}(x,z)=\sum_{k\in J}\sum_{(b,d)\in W}
  \bigl([y^d]D_{ik}(y,z)\bigr)\bigl([y^b]D_{kj}(x,y)\bigr).`
:::

:::proof "lem:direct_factorization"
Take $`[y^0]` in the matrix identity. For any $`a,c`, the only exponent pairs that can
contribute to $`x^a y^0 z^c` on the right are $`(0,d,c)` and $`(a,b,0)` with $`(b,d)\in W`.
Conversely, each such pair contributes the product of the indicated coefficients, with
zero allowed. This proves the formula coefficientwise.

Each slice is a Novikov series by the finiteness condition with one exponent held fixed.
For $`(b,d)\in W` we can compute $`[y^d]f=[y^0](y^b f)` and $`[y^b]g=[y^0](y^d g)`.
Both shifts belong to $`\Gamma`, even if $`\Gamma` is not a group.
:::

# A dual system of fixed sections

:::lem "lem:direct_fixed_projection"
%%%
lean := [Novikov.GPTDirect.project, Novikov.GPTDirect.project_fixed]
uses := ["def:descent_datum", "def:novikov_descent_datum", "def:novikov_multiplication"]
%%%
*(Projection onto fixed sections)*

Define $`P\colon M\to M` by

$$`P(m)(y)=\sum_k\bigl([x^0]F_k(m;x,y)\bigr)e_k(y),`

identifying the one-variable ring in $`y` with $`R`. Then $`P(m)` is fixed for every $`m`,
and $`P(m)=m` if $`m` is fixed.
:::

:::proof "lem:direct_fixed_projection"
Extraction of $`[x^0]` is linear over series in $`y`: multiplication by such a series does
not change the $`x`-exponent. Applying $`\ell_i(y)` to the expansion of $`\delta_{xy}m` and
then taking $`[x^0]` therefore gives

$$`\ell_i(P(m))(y)=[x^0]F_i(m;x,y).`

Now take $`[x^0]` in the three-variable identity for $`F_i`. The factors $`D_{ik}(y,z)` are
independent of $`x`, so

$$`\ell_i(P(m))(z)=\sum_k D_{ik}(y,z)\ell_k(P(m))(y).`

The two sides are the coordinates of $`P(m)(z)` and $`\delta_{yz}P(m)`. The dual system
separates sections, so $`P(m)` is fixed. If $`m` was fixed to begin with, then
$`F_i(m;x,y)=\ell_i(m)(y)` and the definition recovers $`m`.
:::

:::prop "prop:direct_fixed_coordinates"
%%%
lean := [Novikov.GPTDirect.exists_fixed_coordinates]
uses := ["lem:direct_factorization", "lem:direct_fixed_projection"]
%%%
*(Fixed generators and dual functionals)*

For $`s=(k,(b,d))\in J\times W`, set

$$`p_s=P(t^b e_k),\qquad q_s(m)=[y^0]\bigl(y^d F_k(m;x,y)\bigr).`

Then $`p_s` is fixed, $`q_s\colon M\to R` is linear and takes fixed sections into $`A`, and

$$`m=\sum_s q_s(m)p_s\qquad(m\in M).`
:::

:::proof "prop:direct_fixed_coordinates"
The vectors are fixed by {bpref "lem:direct_fixed_projection"}[]. The source scalars act
in $`x`, so the $`q_s` are $`R`-linear. For fixed $`m`, the series
$`F_k(m;x,y)=\ell_k(m)(y)` is independent of $`x`, hence $`q_s(m)` is constant.

The two factors in {bpref "lem:direct_factorization"}[] are precisely

$$`\begin{aligned}
{}[y^d]D_{ik}(y,z)&=[y^0]\bigl(y^b F_i(e_k;y,z)\bigr)=\ell_i(p_s)(z),\\
{}[y^b]D_{kj}(x,y)&=[y^0]\bigl(y^d F_k(e_j;x,y)\bigr)=q_s(e_j)(x).
\end{aligned}`

Since $`\delta_{xz}p_s=p_s(z)`, the factorization says that $`e_j` and
$`\sum_s q_s(e_j)p_s` have the same coordinates after applying $`\delta_{xz}`.
This map is injective: $`\varphi_{xz}` is an isomorphism, and injectivity of
$`m\mapsto m(x)` follows by applying the $`\ell_i` and using the inclusion of one-variable
series into two-variable series. Thus reconstruction holds on the generators $`e_j` and
hence by linearity on all of $`M`.
:::

# Descent

:::thm "thm:direct_descent_equivalence"
%%%
lean := [Novikov.GPTDirect.isConstant, Novikov.GPTDirect.vectToNovikovDescent_isEquivalence]
uses := [
  "prop:direct_fixed_coordinates",
  "lem:constant_descent_fixed_sections",
  "prop:vect_to_novikov_descent_fully_faithful"
]
%%%
*(Direct Novikov descent)*

For every $`M\in\mathsf{NovDD}(A,\Gamma)`, the fixed sections $`N=M^{\mathrm{fix}}` form
a finite projective $`A`-module and evaluation $`\operatorname{Const}_\Gamma(N)\to M` is an
isomorphism. Consequently $`\operatorname{Const}_\Gamma\colon\mathsf{Vect}(A)\to
\mathsf{NovDD}(A,\Gamma)` is an equivalence.
:::

:::proof "thm:direct_descent_equivalence"
By {bpref "prop:direct_fixed_coordinates"}[], reconstruction on $`N` uses coefficients in
$`A`. Thus $`n\mapsto(q_s(n))_s` embeds $`N` as a summand of the finite free module
$`A^{J\times W}`, with retraction $`(a_s)_s\mapsto\sum_s a_s p_s`.

Evaluation is a morphism of descent data by {bpref "lem:constant_descent_fixed_sections"}[].
Its inverse on underlying modules is

$$`M\longrightarrow R\otimes_A N,\qquad m\longmapsto\sum_s q_s(m)\otimes p_s.`

Evaluating this sum gives $`m`. In the other direction, $`1\otimes n` goes to
$`\sum_s q_s(n)\otimes p_s=1\otimes n` because $`q_s(n)\in A`. These tensors generate,
so evaluation is an isomorphism. This proves essential surjectivity. Full faithfulness is
{bpref "prop:vect_to_novikov_descent_fully_faithful"}[].
:::
