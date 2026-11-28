-module(skew_list).
-moduledoc """
Okasaki's skew binary random-access list.

A persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`. On skew lists, each function returns or raises what
the `lists` or `erlang` function its docs name does, on the pinned OTP release.
Requires Erlang/OTP 27 or later.

## Examples

```erlang
1> S = skew_list:from_list([a, b, c]).
2> skew_list:nth(3, skew_list:cons(z, S)).
b
3> skew_list:to_list(skew_list:update(1, x, S)).
[x,b,c]
```
""".

-compile({no_auto_import, [length/1, hd/1, tl/1]}).
%% hd/1 and tl/1 call erlang:hd/1 and erlang:tl/1 on [] on purpose, so an
%% empty skew list raises the BIF's own badarg.
-dialyzer({no_fail_call, [hd/1, tl/1]}).

-export([
    new/0,
    cons/2,
    hd/1,
    tl/1,
    length/1,
    nth/2,
    update/3,
    nthtail/2,
    to_list/1,
    from_list/1,
    reverse/1,
    append/2,
    foldl/3,
    foldr/3,
    map/2,
    filter/2,
    last/1,
    member/2,
    all/2,
    any/2,
    sublist/2,
    sublist/3,
    split/2,
    duplicate/2,
    zip/2,
    unzip/1,
    mapfoldl/3,
    mapfoldr/3
]).
-export_type([skew_list/0, skew_list/1]).

%% The term is the tuple {skew_list, Len, Trees}. Trees is a list of {W, Tree}
%% whose sizes W have the form 2^k - 1 and strictly increase, except that the
%% first two may be equal. A tree of size 1 is the bare element; a larger tree
%% is {X, Left, Right} with children of size W div 2, elements in preorder.
%%
%% Record syntax appears only in patterns and construction, never as field
%% access (S#skew_list.len), which would add a badrecord check and change the
%% exceptions the laws pin.
-record(skew_list, {len :: non_neg_integer(), trees :: [{pos_integer(), tree(term())}]}).
-doc "A skew list of elements of type `T`. Use this module's functions, not its term.".
-opaque skew_list(T) :: #skew_list{len :: non_neg_integer(), trees :: [{pos_integer(), tree(T)}]}.
-doc "A skew list of any elements.".
-type skew_list() :: skew_list(term()).
-type tree(T) :: T | {T, tree(T), tree(T)}.

-doc """
Returns an empty skew list, the counterpart of `[]`. O(1).

## Examples

```erlang
1> skew_list:to_list(skew_list:new()).
[]
```
""".
-doc #{group => ~"Building"}.
-spec new() -> skew_list(none()).
new() -> #skew_list{len = 0, trees = []}.

-doc """
Adds `X` at the front, as `[X | L]` does. O(1).

## Examples

```erlang
1> skew_list:to_list(skew_list:cons(a, skew_list:from_list([b, c]))).
[a,b,c]
```
""".
-doc #{group => ~"Building"}.
-spec cons(T, skew_list(T)) -> skew_list(T).
cons(X, #skew_list{len = Len, trees = Trees}) ->
    #skew_list{len = Len + 1, trees = cons_trees(X, Trees)}.

%% Two equal smallest trees merge under X; otherwise X becomes a new leaf.
cons_trees(X, [{W, T1}, {W, T2} | Rest]) -> [{2 * W + 1, {X, T1, T2}} | Rest];
cons_trees(X, Trees) -> [{1, X} | Trees].

-doc """
Returns the first element. O(1).

Raises `badarg` on an empty list, as `erlang:hd/1` does.

## Examples

```erlang
1> skew_list:hd(skew_list:from_list([a, b, c])).
a
```
""".
-doc #{group => ~"Reading"}.
-spec hd(skew_list(T)) -> T.
hd(#skew_list{trees = Trees = []}) -> erlang:hd(Trees);
hd(#skew_list{trees = [{1, X} | _]}) -> X;
hd(#skew_list{trees = [{_W, {X, _L, _R}} | _]}) -> X.

-doc """
Returns the list without its first element. O(1).

Raises `badarg` on an empty list, as `erlang:tl/1` does.

## Examples

```erlang
1> skew_list:to_list(skew_list:tl(skew_list:from_list([a, b, c]))).
[b,c]
```
""".
-doc #{group => ~"Slicing"}.
-spec tl(skew_list(T)) -> skew_list(T).
tl(#skew_list{trees = Trees = []}) ->
    erlang:tl(Trees);
tl(#skew_list{len = Len, trees = [{1, _X} | Rest]}) ->
    #skew_list{len = Len - 1, trees = Rest};
tl(#skew_list{len = Len, trees = [{W, {_X, L, R}} | Rest]}) ->
    Half = W div 2,
    #skew_list{len = Len - 1, trees = [{Half, L}, {Half, R} | Rest]}.

-doc """
Returns the number of elements, as `erlang:length/1` does. O(1).

## Examples

```erlang
1> skew_list:length(skew_list:from_list([a, b, c])).
3
```
""".
-doc #{group => ~"Reading"}.
-spec length(skew_list()) -> non_neg_integer().
length(#skew_list{len = Len}) -> Len.

-doc """
Returns the element at 1-based position `N`. O(min(N, log n)).

Raises `function_clause` when `N` is not an integer between 1 and
`length(S)`, as `lists:nth/2` does.

## Examples

```erlang
1> skew_list:nth(2, skew_list:from_list([a, b, c])).
b
```
""".
-doc #{group => ~"Reading"}.
-spec nth(pos_integer(), skew_list(T)) -> T.
nth(N, #skew_list{len = Len, trees = Trees}) when is_integer(N), N >= 1, N =< Len ->
    nth_trees(N - 1, Trees).

nth_trees(I, [{W, T} | _]) when I < W -> nth_tree(W, I, T);
nth_trees(I, [{W, _} | Rest]) -> nth_trees(I - W, Rest).

nth_tree(1, 0, X) ->
    X;
nth_tree(_W, 0, {X, _L, _R}) ->
    X;
nth_tree(W, I, {_X, L, _R}) when I =< W div 2 ->
    nth_tree(W div 2, I - 1, L);
nth_tree(W, I, {_X, _L, R}) ->
    Half = W div 2,
    nth_tree(Half, I - 1 - Half, R).

-doc """
Returns `S` with the element at 1-based position `N` replaced by `X`.
O(min(N, log n)).

Raises `function_clause` when `N` is not an integer between 1 and
`length(S)`, as `nth/2` does.

## Examples

```erlang
1> skew_list:to_list(skew_list:update(2, x, skew_list:from_list([a, b, c]))).
[a,x,c]
```
""".
-doc #{group => ~"Transforming"}.
-spec update(pos_integer(), T, skew_list(T)) -> skew_list(T).
update(N, X, #skew_list{len = Len, trees = Trees}) when is_integer(N), N >= 1, N =< Len ->
    #skew_list{len = Len, trees = update_trees(N - 1, X, Trees)}.

update_trees(I, X, [{W, T} | Rest]) when I < W -> [{W, update_tree(W, I, X, T)} | Rest];
update_trees(I, X, [{W, T} | Rest]) -> [{W, T} | update_trees(I - W, X, Rest)].

update_tree(1, 0, X, _Y) ->
    X;
update_tree(_W, 0, X, {_Y, L, R}) ->
    {X, L, R};
update_tree(W, I, X, {Y, L, R}) when I =< W div 2 ->
    {Y, update_tree(W div 2, I - 1, X, L), R};
update_tree(W, I, X, {Y, L, R}) ->
    Half = W div 2,
    {Y, L, update_tree(Half, I - 1 - Half, X, R)}.

-doc """
Returns `S` without its first `N` elements. O(log n).

`nthtail(0, S)` returns `S`. Raises `function_clause` when `N` is not an
integer between 0 and `length(S)`, as `lists:nthtail/2` does.

## Examples

```erlang
1> skew_list:to_list(skew_list:nthtail(2, skew_list:from_list([a, b, c]))).
[c]
```
""".
-doc #{group => ~"Slicing"}.
-spec nthtail(non_neg_integer(), skew_list(T)) -> skew_list(T).
nthtail(0, #skew_list{} = S) ->
    S;
nthtail(N, #skew_list{len = Len, trees = Trees}) when is_integer(N), N >= 1, N =< Len ->
    #skew_list{len = Len - N, trees = drop_trees(N, Trees)}.

%% Skips whole trees, then splits one tree along the path to the new first
%% element. The result is what K calls of tl/1 would give, so it stays canonical.
drop_trees(0, Trees) -> Trees;
drop_trees(K, [{W, _T} | Rest]) when K >= W -> drop_trees(K - W, Rest);
drop_trees(K, [{W, T} | Rest]) -> drop_tree(W, K, T, Rest).

drop_tree(W, 0, T, Rest) ->
    [{W, T} | Rest];
drop_tree(W, K, {_X, _L, R}, Rest) when K > W div 2 ->
    Half = W div 2,
    drop_tree(Half, K - 1 - Half, R, Rest);
drop_tree(W, K, {_X, L, R}, Rest) ->
    Half = W div 2,
    drop_tree(Half, K - 1, L, [{Half, R} | Rest]).

-doc """
Returns the elements as a plain list, in order. O(n).

## Examples

```erlang
1> skew_list:to_list(skew_list:from_list([a, b, c])).
[a,b,c]
```
""".
-doc #{group => ~"Reading"}.
-spec to_list(skew_list(T)) -> [T].
to_list(#skew_list{trees = Trees}) -> to_list_spine(Trees).

to_list_spine([]) -> [];
to_list_spine([{W, T} | Rest]) -> to_list_tree(W, T, to_list_spine(Rest)).

%% The elements of a spine, in order, in front of Acc.
to_list_onto([], Acc) -> Acc;
to_list_onto([{W, T} | Rest], Acc) -> to_list_tree(W, T, to_list_onto(Rest, Acc)).

to_list_tree(1, X, Acc) ->
    [X | Acc];
to_list_tree(W, {X, L, R}, Acc) ->
    Half = W div 2,
    [X | to_list_tree(Half, L, to_list_tree(Half, R, Acc))].

-doc """
Builds a skew list holding the elements of `L` in order. O(length(L)).

Raises `badarg` when `L` is not a proper list, as `erlang:length/1` does.

## Examples

```erlang
1> S = skew_list:from_list([a, b, c]).
2> {skew_list:length(S), skew_list:last(S)}.
{3,c}
```
""".
-doc #{group => ~"Building"}.
-spec from_list([T]) -> skew_list(T).
from_list(L) ->
    build(erlang:length(L), L).

-doc """
Returns a skew list holding the elements of `S` in reverse order, as
`lists:reverse/1` does for plain lists. O(n).

## Examples

```erlang
1> skew_list:to_list(skew_list:reverse(skew_list:from_list([a, b, c]))).
[c,b,a]
```
""".
-doc #{group => ~"Transforming"}.
-spec reverse(skew_list(T)) -> skew_list(T).
reverse(#skew_list{len = N} = S) -> build_rev(N, to_list(S)).

-doc """
Returns a skew list holding the elements of `S1` followed by those of `S2`,
as `lists:append/2` does for plain lists. O(length(S1)).

## Examples

```erlang
1> skew_list:to_list(skew_list:append(skew_list:from_list([a, b]), skew_list:from_list([c]))).
[a,b,c]
```
""".
-doc #{group => ~"Building"}.
-spec append(skew_list(T), skew_list(T)) -> skew_list(T).
%% Rebuilding both lists in one pass is cheaper than consing the elements of
%% S1 onto S2 one by one while S2 is no longer than S1, and is still
%% O(length(S1)) then, as length(S1) + length(S2) =< 2 * length(S1).
append(#skew_list{len = N1, trees = Trees1}, #skew_list{len = N2} = S2) when N2 =< N1 ->
    build(N1 + N2, to_list_onto(Trees1, to_list(S2)));
append(#skew_list{} = S1, #skew_list{} = S2) ->
    from_list_rev(reverse_onto(to_list(S1), []), S2).

-doc """
Folds `F` over the elements of `S` from first to last, as `lists:foldl/3`
does: `F(X1, Acc)`, then `F(X2, Acc1)`, and so on. O(n) calls to `F`.

Raises `function_clause` when `F` is not a fun of arity 2, even for an empty
list. An exception raised by `F` passes through unchanged.

## Examples

```erlang
1> skew_list:foldl(fun(X, Acc) -> [X | Acc] end, [], skew_list:from_list([a, b, c])).
[c,b,a]
```
""".
-doc #{group => ~"Folding"}.
-spec foldl(fun((T, A) -> A), A, skew_list(T)) -> A.
foldl(F, Acc, #skew_list{trees = Trees}) when is_function(F, 2) ->
    foldl_spine(F, Acc, Trees).

foldl_spine(_F, Acc, []) ->
    Acc;
foldl_spine(F, Acc, [{W, T} | Rest]) ->
    Acc1 = foldl_tree(F, Acc, W, T),
    foldl_spine(F, Acc1, Rest).

%% Root, then left, then right: preorder is element order.
foldl_tree(F, Acc, 1, X) ->
    F(X, Acc);
foldl_tree(F, Acc, W, {X, L, R}) ->
    Half = W div 2,
    Acc1 = F(X, Acc),
    Acc2 = foldl_tree(F, Acc1, Half, L),
    foldl_tree(F, Acc2, Half, R).

-doc """
Folds `F` over the elements of `S` from last to first, as `lists:foldr/3`
does: `F(Xn, Acc)`, then `F(Xn-1, Acc1)`, and so on. O(n) calls to `F`.

Raises `function_clause` when `F` is not a fun of arity 2, even for an empty
list. An exception raised by `F` passes through unchanged.

## Examples

```erlang
1> skew_list:foldr(fun(X, Acc) -> [X | Acc] end, [], skew_list:from_list([a, b, c])).
[a,b,c]
```
""".
-doc #{group => ~"Folding"}.
-spec foldr(fun((T, A) -> A), A, skew_list(T)) -> A.
foldr(F, Acc, #skew_list{trees = Trees}) when is_function(F, 2) ->
    foldr_spine(F, Acc, Trees).

foldr_spine(_F, Acc, []) ->
    Acc;
foldr_spine(F, Acc, [{W, T} | Rest]) ->
    Acc1 = foldr_spine(F, Acc, Rest),
    foldr_tree(F, Acc1, W, T).

%% Right, then left, then root: reverse preorder.
foldr_tree(F, Acc, 1, X) ->
    F(X, Acc);
foldr_tree(F, Acc, W, {X, L, R}) ->
    Half = W div 2,
    Acc1 = foldr_tree(F, Acc, Half, R),
    Acc2 = foldr_tree(F, Acc1, Half, L),
    F(X, Acc2).

-doc """
Returns a skew list holding `F(X)` for each element `X` of `S`, as
`lists:map/2` does, calling `F` from the first element to the last. The tree
shapes are kept, so the result is canonical. O(n) calls to `F`.

Raises `function_clause` when `F` is not a fun of arity 1, even for an empty
list. An exception raised by `F` passes through unchanged.

## Examples

```erlang
1> skew_list:to_list(skew_list:map(fun(X) -> X * 2 end, skew_list:from_list([1, 2, 3]))).
[2,4,6]
```
""".
-doc #{group => ~"Transforming"}.
-spec map(fun((T) -> U), skew_list(T)) -> skew_list(U).
map(F, #skew_list{len = Len, trees = Trees}) when is_function(F, 1) ->
    #skew_list{len = Len, trees = map_spine(F, Trees)}.

map_spine(_F, []) ->
    [];
map_spine(F, [{W, T} | Rest]) ->
    T1 = map_tree(F, W, T),
    Rest1 = map_spine(F, Rest),
    [{W, T1} | Rest1].

%% Root, then left, then right, each call bound before the next.
map_tree(F, 1, X) ->
    F(X);
map_tree(F, W, {X, L, R}) ->
    Half = W div 2,
    Y = F(X),
    L1 = map_tree(F, Half, L),
    R1 = map_tree(F, Half, R),
    {Y, L1, R1}.

-doc """
Returns a skew list holding the elements `X` of `S` for which `Pred(X)` is
`true`, in order, as `lists:filter/2` does, calling `Pred` from the first
element to the last. O(n) calls to `Pred`.

Raises `function_clause` when `Pred` is not a fun of arity 1, even for an
empty list, and `{bad_filter, V}` when `Pred` returns a non-boolean `V`. An
exception raised by `Pred` passes through unchanged.

## Examples

```erlang
1> Odd = fun(X) -> X rem 2 =:= 1 end.
2> skew_list:to_list(skew_list:filter(Odd, skew_list:from_list([1, 2, 3, 4, 5]))).
[1,3,5]
```
""".
-doc #{group => ~"Transforming"}.
-spec filter(fun((T) -> boolean()), skew_list(T)) -> skew_list(T).
filter(Pred, #skew_list{trees = Trees}) when is_function(Pred, 1) ->
    Kept = filter_spine(Pred, Trees, []),
    build_rev(erlang:length(Kept), Kept).

%% Kept holds the kept elements, last kept first.
filter_spine(_Pred, [], Kept) ->
    Kept;
filter_spine(Pred, [{W, T} | Rest], Kept) ->
    Kept1 = filter_tree(Pred, W, T, Kept),
    filter_spine(Pred, Rest, Kept1).

%% Root, then left, then right.
filter_tree(Pred, 1, X, Kept) ->
    B = Pred(X),
    filter_keep(B, X, Kept);
filter_tree(Pred, W, {X, L, R}, Kept) ->
    Half = W div 2,
    B = Pred(X),
    Kept1 = filter_keep(B, X, Kept),
    Kept2 = filter_tree(Pred, Half, L, Kept1),
    filter_tree(Pred, Half, R, Kept2).

filter_keep(true, X, Kept) -> [X | Kept];
filter_keep(false, _X, Kept) -> Kept;
filter_keep(V, _X, _Kept) -> error({bad_filter, V}).

-doc """
Returns the last element. O(log n).

Raises `function_clause` on an empty list, as `lists:last/1` does.

## Examples

```erlang
1> skew_list:last(skew_list:from_list([a, b, c])).
c
```
""".
-doc #{group => ~"Reading"}.
-spec last(skew_list(T)) -> T.
last(#skew_list{trees = Trees}) -> last_spine(Trees).

last_spine([{W, T}]) -> last_tree(W, T);
last_spine([_ | Rest]) -> last_spine(Rest).

%% The rightmost leaf.
last_tree(1, X) -> X;
last_tree(W, {_X, _L, R}) -> last_tree(W div 2, R).

-doc """
Returns `true` if `X` is `=:=` to some element of `S`, as `lists:member/2`
does. Stops at the first match. O(n).

## Examples

```erlang
1> skew_list:member(b, skew_list:from_list([a, b, c])).
true
```
""".
-doc #{group => ~"Reading"}.
-spec member(term(), skew_list()) -> boolean().
member(X, #skew_list{trees = Trees}) -> member_spine(X, Trees).

member_spine(_X, []) -> false;
member_spine(X, [{W, T} | Rest]) -> member_tree(X, W, T) orelse member_spine(X, Rest).

member_tree(X, 1, Y) ->
    X =:= Y;
member_tree(X, W, {Y, L, R}) ->
    X =:= Y orelse member_tree(X, W div 2, L) orelse member_tree(X, W div 2, R).

-doc """
Returns `true` if `Pred(X)` is `true` for every element `X` of `S`, as
`lists:all/2` does, calling `Pred` from the first element and stopping at
the first `false`. O(n) calls to `Pred`.

Raises `function_clause` when `Pred` is not a fun of arity 1, even for an
empty list, and `{case_clause, V}` when `Pred` returns a non-boolean `V`.

## Examples

```erlang
1> skew_list:all(fun(X) -> X > 0 end, skew_list:from_list([1, 2, 3])).
true
```
""".
-doc #{group => ~"Reading"}.
-spec all(fun((T) -> boolean()), skew_list(T)) -> boolean().
all(Pred, #skew_list{trees = Trees}) when is_function(Pred, 1) -> all_spine(Pred, Trees).

all_spine(_Pred, []) -> true;
all_spine(Pred, [{W, T} | Rest]) -> all_tree(Pred, W, T) andalso all_spine(Pred, Rest).

all_tree(Pred, 1, X) ->
    bool(Pred(X));
all_tree(Pred, W, {X, L, R}) ->
    bool(Pred(X)) andalso all_tree(Pred, W div 2, L) andalso all_tree(Pred, W div 2, R).

-doc """
Returns `true` if `Pred(X)` is `true` for some element `X` of `S`, as
`lists:any/2` does, calling `Pred` from the first element and stopping at
the first `true`. O(n) calls to `Pred`.

Raises `function_clause` when `Pred` is not a fun of arity 1, even for an
empty list, and `{case_clause, V}` when `Pred` returns a non-boolean `V`.

## Examples

```erlang
1> skew_list:any(fun(X) -> X > 2 end, skew_list:from_list([1, 2, 3])).
true
```
""".
-doc #{group => ~"Reading"}.
-spec any(fun((T) -> boolean()), skew_list(T)) -> boolean().
any(Pred, #skew_list{trees = Trees}) when is_function(Pred, 1) -> any_spine(Pred, Trees).

any_spine(_Pred, []) -> false;
any_spine(Pred, [{W, T} | Rest]) -> any_tree(Pred, W, T) orelse any_spine(Pred, Rest).

any_tree(Pred, 1, X) ->
    bool(Pred(X));
any_tree(Pred, W, {X, L, R}) ->
    bool(Pred(X)) orelse any_tree(Pred, W div 2, L) orelse any_tree(Pred, W div 2, R).

%% A predicate result: raises {case_clause, V} for a non-boolean, as lists does.
bool(V) ->
    case V of
        true -> true;
        false -> false
    end.

-doc """
Returns the first `Len` elements of `S`, or all of them when `S` is shorter,
as `lists:sublist/2` does. O(Len + log n).

Raises `function_clause` when `Len` is not an integer `>= 0`.

## Examples

```erlang
1> skew_list:to_list(skew_list:sublist(skew_list:from_list([a, b, c, d]), 2)).
[a,b]
```
""".
-doc #{group => ~"Slicing"}.
-spec sublist(skew_list(T), non_neg_integer()) -> skew_list(T).
sublist(#skew_list{trees = Trees}, Len) when is_integer(Len), Len >= 0 ->
    Taken = take_trees(Len, Trees, []),
    build_rev(erlang:length(Taken), Taken).

-doc """
Returns up to `Len` elements of `S` starting at 1-based position `Start`, as
`lists:sublist/3` does. O(Len + log n).

When `Start - 1` is past the end the result is empty, whatever `Len` is.
Otherwise raises `function_clause` when `Start` is not an integer `>= 1` or
`Len` is not an integer `>= 0`, as `lists:sublist/3` does.

## Examples

```erlang
1> skew_list:to_list(skew_list:sublist(skew_list:from_list([a, b, c, d]), 2, 2)).
[b,c]
```
""".
-doc #{group => ~"Slicing"}.
-spec sublist(skew_list(T), pos_integer(), non_neg_integer()) -> skew_list(T).
sublist(#skew_list{} = S, Start, Len) when is_integer(Start), Start >= 1 ->
    sublist_from(S, Start - 1, Len).

%% Past the end the result is empty whatever Len is; otherwise sublist/2
%% checks Len.
sublist_from(#skew_list{len = Size}, Skip, _Len) when Skip > Size -> new();
sublist_from(S, Skip, Len) -> sublist(nthtail(Skip, S), Len).

-doc """
Splits `S` after its first `N` elements, as `lists:split/2` does: returns
`{Prefix, Suffix}`. O(N + log n).

Raises `badarg` when `N` is not an integer between 0 and `length(S)`.

## Examples

```erlang
1> {P, Q} = skew_list:split(1, skew_list:from_list([a, b, c])).
2> {skew_list:to_list(P), skew_list:to_list(Q)}.
{[a],[b,c]}
```
""".
-doc #{group => ~"Slicing"}.
-spec split(non_neg_integer(), skew_list(T)) -> {skew_list(T), skew_list(T)}.
split(N, #skew_list{len = Size, trees = Trees} = S) when is_integer(N), N >= 0, N =< Size ->
    {build_rev(N, take_trees(N, Trees, [])), nthtail(N, S)};
split(_N, #skew_list{}) ->
    error(badarg).

%% The first K elements, last first, onto Acc: a preorder walk that stops
%% once K elements are taken.
take_trees(0, _Trees, Acc) ->
    Acc;
take_trees(_K, [], Acc) ->
    Acc;
take_trees(K, [{W, T} | Rest], Acc) when K >= W ->
    take_trees(K - W, Rest, push_tree(W, T, Acc));
take_trees(K, [{W, T} | _Rest], Acc) ->
    take_tree(K, W, T, Acc).

%% The first K elements of a tree of size W, for K < W, pushed onto Acc. A
%% subtree taken whole is pushed without counting.
take_tree(0, _W, _T, Acc) ->
    Acc;
take_tree(K, W, {X, L, R}, Acc) when K > W div 2 ->
    Half = W div 2,
    take_tree(K - 1 - Half, Half, R, push_tree(Half, L, [X | Acc]));
take_tree(K, W, {X, L, _R}, Acc) ->
    take_tree(K - 1, W div 2, L, [X | Acc]).

%% The elements of a tree of size W pushed onto Acc, the last on top.
push_tree(1, X, Acc) ->
    [X | Acc];
push_tree(W, {X, L, R}, Acc) ->
    Half = W div 2,
    push_tree(Half, R, push_tree(Half, L, [X | Acc])).

-doc """
Returns a skew list of `N` copies of `X`, as `lists:duplicate/2` does.
O(log n) time and memory: equal subtrees are shared. Sending the result to
another process or storing it in ETS copies it flat, at O(n).

Raises `function_clause` when `N` is not an integer `>= 0`.

## Examples

```erlang
1> skew_list:to_list(skew_list:duplicate(3, x)).
[x,x,x]
```
""".
-doc #{group => ~"Building"}.
-spec duplicate(non_neg_integer(), T) -> skew_list(T).
duplicate(N, X) when is_integer(N), N >= 0 ->
    #skew_list{len = N, trees = dup_trees(spine_sizes(N), X)}.

dup_trees([], _X) -> [];
dup_trees([W | Ws], X) -> [{W, dup_tree(W, X)} | dup_trees(Ws, X)].

%% A complete tree of size W, its two subtrees shared.
dup_tree(1, X) ->
    X;
dup_tree(W, X) ->
    T = dup_tree(W div 2, X),
    {X, T, T}.

-doc """
Pairs the elements of `S1` and `S2` position by position, as `lists:zip/2`
does. Lists of equal length have the same tree shapes, so the trees are
paired directly. O(n).

Raises `function_clause` when the lengths differ.

## Examples

```erlang
1> skew_list:to_list(skew_list:zip(skew_list:from_list([a, b]), skew_list:from_list([1, 2]))).
[{a,1},{b,2}]
```
""".
-doc #{group => ~"Transforming"}.
-spec zip(skew_list(A), skew_list(B)) -> skew_list({A, B}).
zip(#skew_list{len = N, trees = As}, #skew_list{len = N, trees = Bs}) ->
    #skew_list{len = N, trees = zip_spine(As, Bs)}.

zip_spine([], []) -> [];
zip_spine([{W, A} | As], [{W, B} | Bs]) -> [{W, zip_tree(W, A, B)} | zip_spine(As, Bs)].

zip_tree(1, X, Y) ->
    {X, Y};
zip_tree(W, {X, L1, R1}, {Y, L2, R2}) ->
    {{X, Y}, zip_tree(W div 2, L1, L2), zip_tree(W div 2, R1, R2)}.

-doc """
Splits a skew list of pairs into the list of first and the list of second
elements, as `lists:unzip/1` does. Both keep the tree shapes. O(n).

Raises `function_clause` when an element is not a 2-tuple.

## Examples

```erlang
1> {L, R} = skew_list:unzip(skew_list:from_list([{a, 1}, {b, 2}])).
2> {skew_list:to_list(L), skew_list:to_list(R)}.
{[a,b],[1,2]}
```
""".
-doc #{group => ~"Transforming"}.
-spec unzip(skew_list({A, B})) -> {skew_list(A), skew_list(B)}.
unzip(#skew_list{len = N, trees = Trees}) ->
    {As, Bs} = unzip_spine(Trees),
    {#skew_list{len = N, trees = As}, #skew_list{len = N, trees = Bs}}.

unzip_spine([]) ->
    {[], []};
unzip_spine([{W, T} | Rest]) ->
    {A, B} = unzip_tree(W, T),
    {As, Bs} = unzip_spine(Rest),
    {[{W, A} | As], [{W, B} | Bs]}.

unzip_tree(1, X) ->
    unzip_pair(X);
unzip_tree(W, {X, L, R}) ->
    {A, B} = unzip_pair(X),
    {L1, L2} = unzip_tree(W div 2, L),
    {R1, R2} = unzip_tree(W div 2, R),
    {{A, L1, R1}, {B, L2, R2}}.

%% Raises function_clause for an element that is not a 2-tuple.
unzip_pair({X, Y}) -> {X, Y}.

-doc """
Maps and folds in one pass from the first element to the last, as
`lists:mapfoldl/3` does: `F(X, Acc)` returns `{Y, Acc1}`. The tree shapes are
kept. O(n) calls to `F`.

Raises `function_clause` when `F` is not a fun of arity 2, even for an empty
list, and `{badmatch, V}` when `F` returns a `V` that is not a 2-tuple.

## Examples

```erlang
1> F = fun(X, Sum) -> {X * 2, Sum + X} end.
2> {S, Sum} = skew_list:mapfoldl(F, 0, skew_list:from_list([1, 2, 3])).
3> {skew_list:to_list(S), Sum}.
{[2,4,6],6}
```
""".
-doc #{group => ~"Folding"}.
-spec mapfoldl(fun((T, A) -> {U, A}), A, skew_list(T)) -> {skew_list(U), A}.
mapfoldl(F, Acc, #skew_list{len = N, trees = Trees}) when is_function(F, 2) ->
    {Trees1, Acc1} = mapfoldl_spine(F, Acc, Trees),
    {#skew_list{len = N, trees = Trees1}, Acc1}.

mapfoldl_spine(_F, Acc, []) ->
    {[], Acc};
mapfoldl_spine(F, Acc, [{W, T} | Rest]) ->
    {T1, Acc1} = mapfoldl_tree(F, Acc, W, T),
    {Rest1, Acc2} = mapfoldl_spine(F, Acc1, Rest),
    {[{W, T1} | Rest1], Acc2}.

%% Root, then left, then right.
mapfoldl_tree(F, Acc, 1, X) ->
    {Y, Acc1} = F(X, Acc),
    {Y, Acc1};
mapfoldl_tree(F, Acc, W, {X, L, R}) ->
    {Y, Acc1} = F(X, Acc),
    {L1, Acc2} = mapfoldl_tree(F, Acc1, W div 2, L),
    {R1, Acc3} = mapfoldl_tree(F, Acc2, W div 2, R),
    {{Y, L1, R1}, Acc3}.

-doc """
Maps and folds in one pass from the last element to the first, as
`lists:mapfoldr/3` does. The tree shapes are kept. O(n) calls to `F`.

Raises `function_clause` when `F` is not a fun of arity 2, even for an empty
list, and `{badmatch, V}` when `F` returns a `V` that is not a 2-tuple.

## Examples

```erlang
1> F = fun(X, Sum) -> {Sum, Sum + X} end.
2> {S, Sum} = skew_list:mapfoldr(F, 0, skew_list:from_list([1, 2, 3])).
3> {skew_list:to_list(S), Sum}.
{[5,3,0],6}
```
""".
-doc #{group => ~"Folding"}.
-spec mapfoldr(fun((T, A) -> {U, A}), A, skew_list(T)) -> {skew_list(U), A}.
mapfoldr(F, Acc, #skew_list{len = N, trees = Trees}) when is_function(F, 2) ->
    {Trees1, Acc1} = mapfoldr_spine(F, Acc, Trees),
    {#skew_list{len = N, trees = Trees1}, Acc1}.

mapfoldr_spine(_F, Acc, []) ->
    {[], Acc};
mapfoldr_spine(F, Acc, [{W, T} | Rest]) ->
    {Rest1, Acc1} = mapfoldr_spine(F, Acc, Rest),
    {T1, Acc2} = mapfoldr_tree(F, Acc1, W, T),
    {[{W, T1} | Rest1], Acc2}.

%% Right, then left, then root.
mapfoldr_tree(F, Acc, 1, X) ->
    {Y, Acc1} = F(X, Acc),
    {Y, Acc1};
mapfoldr_tree(F, Acc, W, {X, L, R}) ->
    {R1, Acc1} = mapfoldr_tree(F, Acc, W div 2, R),
    {L1, Acc2} = mapfoldr_tree(F, Acc1, W div 2, L),
    {Y, Acc3} = F(X, Acc2),
    {{Y, L1, R1}, Acc3}.

%% The canonical skew list of the N elements of Xs, built in one pass: the
%% spine sizes for N are known, so each tree is filled in preorder straight
%% from the list. build_rev/2 builds the reverse of Xs.
build(N, Xs) -> #skew_list{len = N, trees = fill_spine(spine_sizes(N), Xs)}.

build_rev(N, Xs) ->
    {Trees, _Rest} = fill_spine_rev(spine_sizes(N), Xs),
    #skew_list{len = N, trees = Trees}.

%% The canonical spine sizes for N elements, smallest first: the largest size
%% 2^k - 1 that fits, from the largest down; only the last size can repeat.
spine_sizes(N) -> spine_sizes(N, top_size(N, 1), []).

%% The largest size 2^k - 1 that is at most N, for N >= 1.
top_size(N, W) when 2 * W + 1 =< N -> top_size(N, 2 * W + 1);
top_size(_N, W) -> W.

spine_sizes(0, _W, Acc) -> Acc;
spine_sizes(N, W, Acc) when W =< N -> spine_sizes(N - W, W, [W | Acc]);
spine_sizes(N, W, Acc) -> spine_sizes(N, W div 2, Acc).

fill_spine([], _Xs) ->
    [];
fill_spine([W | Ws], Xs) ->
    {T, Rest} = fill_tree(W, Xs),
    [{W, T} | fill_spine(Ws, Rest)].

%% The complete tree of size W on the first W elements of Xs, in preorder,
%% and the elements left over. Sizes 3, 7 and 15 are written out, which saves
%% a returned pair for each small subtree.
fill_tree(1, [X | Rest]) ->
    {X, Rest};
fill_tree(3, [X, A, B | Rest]) ->
    {{X, A, B}, Rest};
fill_tree(7, [X, A, B, C, D, E, F | Rest]) ->
    {{X, {A, B, C}, {D, E, F}}, Rest};
fill_tree(15, [X, A, B, C, D, E, F, G, H, I, J, K, L, M, N | Rest]) ->
    {{X, {A, {B, C, D}, {E, F, G}}, {H, {I, J, K}, {L, M, N}}}, Rest};
fill_tree(W, [X | Rest0]) ->
    Half = W div 2,
    {Left, Rest1} = fill_tree(Half, Rest0),
    {Right, Rest2} = fill_tree(Half, Rest1),
    {{X, Left, Right}, Rest2}.

%% The spine of the reverse of the first elements of Xs: the last tree takes
%% the first elements, so it is filled first.
fill_spine_rev([], Xs) ->
    {[], Xs};
fill_spine_rev([W | Ws], Xs) ->
    {Trees, Rest} = fill_spine_rev(Ws, Xs),
    {T, Rest1} = fill_tree_rev(W, Rest),
    {[{W, T} | Trees], Rest1}.

%% fill_tree/2 on the first W elements of Xs reversed.
fill_tree_rev(1, [X | Rest]) ->
    {X, Rest};
fill_tree_rev(3, [B, A, X | Rest]) ->
    {{X, A, B}, Rest};
fill_tree_rev(7, [F, E, D, C, B, A, X | Rest]) ->
    {{X, {A, B, C}, {D, E, F}}, Rest};
fill_tree_rev(15, [N, M, L, K, J, I, H, G, F, E, D, C, B, A, X | Rest]) ->
    {{X, {A, {B, C, D}, {E, F, G}}, {H, {I, J, K}, {L, M, N}}}, Rest};
fill_tree_rev(W, Xs) ->
    Half = W div 2,
    {Right, Rest1} = fill_tree_rev(Half, Xs),
    {Left, [X | Rest2]} = fill_tree_rev(Half, Rest1),
    {{X, Left, Right}, Rest2}.

%% Conses each element of the list onto S in turn, so the last element ends
%% up first. Works on the bare spine and builds the record once.
from_list_rev(Xs, #skew_list{len = Len, trees = Trees}) -> cons_all(Xs, Len, Trees).

%% cons/2 without the record, one element at a time.
cons_all([], Len, Trees) -> #skew_list{len = Len, trees = Trees};
cons_all([X | Rest], Len, Trees) -> cons_all(Rest, Len + 1, cons_trees(X, Trees)).

%% Reverses the list onto Acc; local because this module calls no lists functions.
reverse_onto([], Acc) -> Acc;
reverse_onto([X | Rest], Acc) -> reverse_onto(Rest, [X | Acc]).
