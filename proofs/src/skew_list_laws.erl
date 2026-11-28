-module(skew_list_laws).
-moduledoc """
Lynx laws for `skew_list`. Never shipped.

Every `-law`/`-proof` pair comes before the first function. Law names differ
from predicate names (`<law>_ensures`, `<law>_requires`) because Lynx looks
laws and functions up by the same name and arity.
""".

-export([
    new_matches_list_ensures/0,
    new_preserves_valid_ensures/0,
    is_valid/1,
    elements/1
]).

-law(#{name => {new_matches_list, []}, ensures => new_matches_list_ensures}).
-proof(
    ~"""
simp [«new_matches_list_ensures/0», Erlang.skew_list.«new/0», «elements/1», «elements_spine/2»]
"""
).

-law(#{name => {new_preserves_valid, []}, ensures => new_preserves_valid_ensures}).
-proof(
    ~"""
simp [«new_preserves_valid_ensures/0», Erlang.skew_list.«new/0», «is_valid/1», «spine_ok/1»,
  «sum_sizes/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Erlang.erlang.«and/2»,
  Lynx.Except.guard, Lynx.Except.tryWith]
"""
).

%% Predicates

new_matches_list_ensures() -> elements(skew_list:new()) =:= [].

new_preserves_valid_ensures() -> is_valid(skew_list:new()).

%% Trusted helpers. A maintainer reviews these before laws use them.

-doc "The elements of a skew list in order: the reference every results law compares against.".
elements({skew_list, _Len, Trees}) -> elements_spine(Trees, []).

elements_spine([], Acc) -> Acc;
elements_spine([{W, T} | Rest], Acc) -> elements_tree(W, T, elements_spine(Rest, Acc)).

elements_tree(1, X, Acc) ->
    [X | Acc];
elements_tree(W, {X, L, R}, Acc) ->
    Half = W div 2,
    [X | elements_tree(Half, L, elements_tree(Half, R, Acc))].

-doc """
Validity V1-V3: every size is 2^k - 1 and matches its tree; sizes strictly
increase except that the first two may be equal; Len is the sum of sizes.
""".
is_valid({skew_list, Len, Trees}) when is_integer(Len), Len >= 0 ->
    spine_ok(Trees) andalso sum_sizes(Trees) =:= Len;
is_valid(_) ->
    false.

spine_ok([]) ->
    true;
spine_ok([{W, T}]) ->
    tree_ok(W, T);
spine_ok([{W1, T1}, {W2, T2} | Rest]) ->
    tree_ok(W1, T1) andalso is_integer(W2) andalso W1 =< W2 andalso ascending([{W2, T2} | Rest]);
spine_ok(_) ->
    false.

ascending([{W, T}]) ->
    tree_ok(W, T);
ascending([{W1, T1}, {W2, T2} | Rest]) ->
    tree_ok(W1, T1) andalso is_integer(W2) andalso W1 < W2 andalso ascending([{W2, T2} | Rest]);
ascending(_) ->
    false.

tree_ok(1, _X) ->
    true;
tree_ok(W, {_X, L, R}) when is_integer(W), W >= 3, W rem 2 =:= 1 ->
    tree_ok(W div 2, L) andalso tree_ok(W div 2, R);
tree_ok(_, _) ->
    false.

sum_sizes([]) -> 0;
sum_sizes([{W, _} | Rest]) -> W + sum_sizes(Rest).
