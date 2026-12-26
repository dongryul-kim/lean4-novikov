module

public import Verso
public import VersoManual
public import VersoBlueprint

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Overview" =>
%%%
tag := "sec:overview"
number := false
%%%

This blueprint follows the order of the paper. It first develops Novikov series and Novikov
isocrystals, then introduces Novikov descent data and the comparison between descent data and
isocrystals. The remaining sections prove essential surjectivity by passing successively
through algebraically closed fields, products of such fields, reduced rings, arbitrary
coefficient rings, and finally arbitrary exponent monoids.

The {ref "sec:direct_descent"}[appendix] gives an alternative proof by extracting coefficients
from the cocycle matrix. It works directly over $`A` and $`\Gamma` and requires only the
sections on Novikov series and descent data.

# Numbering convention

Statements are numbered locally within each blueprint section. A parenthetical label such as
“Proposition 4.8” records the corresponding number in the paper; headings without such a label
name supporting results introduced for the formalization.

# Main theorem

The main result is Theorem 1.1 of the paper, restated and proved there as Theorem 4.9. Let $`A`
be a commutative ring and let $`\Gamma\subseteq\mathbb{R}` be an additive submonoid. The goal
is the equivalence

$$`\operatorname{Const}_\Gamma\colon
\mathsf{Vect}(A)\xrightarrow{\ \sim\ }\mathsf{NovDD}(A,\Gamma),`

where the source is the category of finite projective $`A`-modules and the target is the
category of Novikov descent data. This is proved in
{bpref "thm:novikov_descent_equivalence"}[].

# Proof architecture

The proof following the paper has three stages.

1. The sections on Novikov series, isocrystals, and descent establish the algebraic foundations,
   full faithfulness of constant objects, and the fully faithful comparison from real-exponent
   descent data to isocrystals.
2. For real exponents, essential surjectivity is proved first over an algebraically closed field,
   then over products of algebraically closed fields and reduced rings. Square-zero deformation
   and a finitely generated nilpotent quotient reduce the general coefficient ring to the
   reduced case.
3. Extending exponents from $`\Gamma` to $`\mathbb{R}` preserves fixed sections by a support
   calculation. Applied to internal Hom, this gives full faithfulness, so the trivialization
   from the real-exponent theorem lifts uniquely to $`\Gamma`.

# Notation

Throughout the blueprint:

* $`A((t_1^\Gamma,\dotsc,t_n^\Gamma))` denotes the $`n`-variable Novikov ring with coefficients
  in $`A` and exponents in $`\Gamma`; in one variable we write $`A((t^\Gamma))`.
* $`\mathsf{Vect}(A)` denotes the category of finite projective $`A`-modules.
* $`\mathsf{NovIsoc}(A)` denotes the category of real-exponent Novikov isocrystals for the fixed
  dilation factor $`\lambda>1`.
* $`\mathsf{NovDD}(A,\Gamma)` denotes the category of Novikov descent data with exponent monoid
  $`\Gamma`. When $`\Gamma=\mathbb{R}`, the exponent is sometimes omitted.
* $`\operatorname{Const}_\Gamma(P)` denotes the constant descent datum associated to $`P`; the
  subscript is omitted in the real-exponent sections.
* $`M_B` denotes coefficient base change along a specified map $`A\to B`, while $`M_{\mathbb{R}}`
  denotes extension of exponents from $`\Gamma` to $`\mathbb{R}`.
* $`\pi_i^\ast` denotes a face map and, by the same notation, the induced scalar extension of
  modules along that map.
