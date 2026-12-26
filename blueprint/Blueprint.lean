module

public import Verso
public import VersoManual
public import VersoBlueprint
public import VersoBlueprint.Commands.Graph
public import VersoBlueprint.Commands.Summary
public import Blueprint.Overview
public import Blueprint.Series
public import Blueprint.Isocrystal
public import Blueprint.Descent
public import Blueprint.AlgebraicallyClosed
public import Blueprint.ProductAlgebraicallyClosed
public import Blueprint.Reduced
public import Blueprint.SquareZero
public import Blueprint.Real
public import Blueprint.Exponent
public import Blueprint.Direct

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Lean 4 formalization of Novikov descent" =>
%%%
shortTitle := "Novikov descent"
authors := ["Dongryul Kim"]
%%%

This is the blueprint for the Lean formalization of
[Descending finite projective modules from a Novikov ring](https://arxiv.org/abs/2402.17852).

[Source code](https://github.com/dongryul-kim/lean4-novikov) ·
[Lean API](https://dongryul-kim.github.io/lean4-novikov/docs/) ·
[Blueprint PDF](https://dongryul-kim.github.io/lean4-novikov/blueprint.pdf)

{include 0 Blueprint.Overview}
{include 0 Blueprint.Series}
{include 0 Blueprint.Isocrystal}
{include 0 Blueprint.Descent}
{include 0 Blueprint.AlgebraicallyClosed}
{include 0 Blueprint.ProductAlgebraicallyClosed}
{include 0 Blueprint.Reduced}
{include 0 Blueprint.SquareZero}
{include 0 Blueprint.Real}
{include 0 Blueprint.Exponent}
{include 0 Blueprint.Direct}

{blueprint_graph}
{blueprint_summary}
