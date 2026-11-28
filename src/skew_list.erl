-module(skew_list).
-moduledoc """
Okasaki's skew binary random-access list.

A persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`.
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
    filter/2
]).
-export_type([skew_list/0, skew_list/1]).

%% #skew_list{len = Len, trees = Trees}, the tuple {skew_list, Len, Trees}. Record
%% syntax is used only in patterns and construction, never field access, so the
%% compiled code and its exceptions are those of plain tuple patterns.
%% Trees is a list of {W, Tree} with sizes of the
%% form 2^k - 1, strictly increasing except that the first two may be equal.
%% A tree of size 1 is the bare element; a larger tree is {X, Left, Right}
%% with children of size W div 2. Elements are stored in preorder.
-record(skew_list, {len :: non_neg_integer(), trees :: [{pos_integer(), tree(term())}]}).
-opaque skew_list(T) :: #skew_list{len :: non_neg_integer(), trees :: [{pos_integer(), tree(T)}]}.
-type skew_list() :: skew_list(term()).
-type tree(T) :: T | {T, tree(T), tree(T)}.

-doc """
Returns an empty skew list. O(1).

Oracle: `[]`.
""".
-spec new() -> skew_list(none()).
new() -> #skew_list{len = 0, trees = []}.

-doc """
Adds `X` at the front. O(1).

Oracle: `[X | L]`.
""".
-spec cons(T, skew_list(T)) -> skew_list(T).
cons(X, #skew_list{len = Len, trees = [{W, T1}, {W, T2} | Rest]}) ->
    #skew_list{len = Len + 1, trees = [{1 + W + W, {X, T1, T2}} | Rest]};
cons(X, #skew_list{len = Len, trees = Trees}) ->
    #skew_list{len = Len + 1, trees = [{1, X} | Trees]}.

-doc """
Returns the first element. O(1).

Oracle: `erlang:hd/1`; raises `badarg` on an empty list.
""".
-spec hd(skew_list(T)) -> T.
hd(#skew_list{len = _Len, trees = Trees = []}) -> erlang:hd(Trees);
hd(#skew_list{len = _Len, trees = [{1, X} | _]}) -> X;
hd(#skew_list{len = _Len, trees = [{_W, {X, _L, _R}} | _]}) -> X.

-doc """
Returns the list without its first element. O(1).

Oracle: `erlang:tl/1`; raises `badarg` on an empty list.
""".
-spec tl(skew_list(T)) -> skew_list(T).
tl(#skew_list{len = _Len, trees = Trees = []}) ->
    erlang:tl(Trees);
tl(#skew_list{len = Len, trees = [{1, _X} | Rest]}) ->
    #skew_list{len = Len - 1, trees = Rest};
tl(#skew_list{len = Len, trees = [{W, {_X, L, R}} | Rest]}) ->
    Half = W div 2,
    #skew_list{len = Len - 1, trees = [{Half, L}, {Half, R} | Rest]}.

-doc """
Returns the number of elements. O(1).

Oracle: `erlang:length/1`.
""".
-spec length(skew_list()) -> non_neg_integer().
length(#skew_list{len = Len, trees = _Trees}) -> Len.

-doc """
Returns the element at 1-based position `N`. O(min(N, log n)).

Oracle: `lists:nth/2`; raises `function_clause` when `N` is not an integer
between 1 and `length(S)`.
""".
-spec nth(pos_integer(), skew_list(T)) -> T.
nth(N, #skew_list{len = Len, trees = Trees}) when is_integer(N), N >= 1, N =< Len ->
    nth_trees(N - 1, Trees);
nth(_N, #skew_list{len = _Len, trees = _Trees}) ->
    erlang:error(function_clause).

nth_trees(I, [{W, T} | _]) when I < W -> nth_tree(W, I, T);
nth_trees(I, [{W, _} | Rest]) -> nth_trees(I - W, Rest).

nth_tree(1, 0, X) ->
    X;
nth_tree(_W, 0, {X, _L, _R}) ->
    X;
nth_tree(W, I, {_X, L, R}) ->
    Half = W div 2,
    case I =< Half of
        true -> nth_tree(Half, I - 1, L);
        false -> nth_tree(Half, I - 1 - Half, R)
    end.

-doc """
Returns `S` with the element at 1-based position `N` replaced by `X`.
O(min(N, log n)).

Raises `function_clause` when `N` is not an integer between 1 and
`length(S)`, as `nth/2` does.
""".
-spec update(pos_integer(), T, skew_list(T)) -> skew_list(T).
update(N, X, #skew_list{len = Len, trees = Trees}) when is_integer(N), N >= 1, N =< Len ->
    #skew_list{len = Len, trees = update_trees(N - 1, X, Trees)};
update(_N, _X, #skew_list{len = _Len, trees = _Trees}) ->
    erlang:error(function_clause).

update_trees(I, X, [{W, T} | Rest]) when I < W -> [{W, update_tree(W, I, X, T)} | Rest];
update_trees(I, X, [{W, T} | Rest]) -> [{W, T} | update_trees(I - W, X, Rest)].

update_tree(1, 0, X, _Y) ->
    X;
update_tree(_W, 0, X, {_Y, L, R}) ->
    {X, L, R};
update_tree(W, I, X, {Y, L, R}) ->
    Half = W div 2,
    case I =< Half of
        true -> {Y, update_tree(Half, I - 1, X, L), R};
        false -> {Y, L, update_tree(Half, I - 1 - Half, X, R)}
    end.

-doc """
Returns `S` without its first `N` elements. O(log n).

Oracle: `lists:nthtail/2`. `nthtail(0, S)` returns `S`; raises
`function_clause` when `N` is not an integer between 0 and `length(S)`.
""".
-spec nthtail(non_neg_integer(), skew_list(T)) -> skew_list(T).
nthtail(0, S = #skew_list{len = _Len, trees = _Trees}) ->
    S;
nthtail(N, #skew_list{len = Len, trees = Trees}) when is_integer(N), N >= 1, N =< Len ->
    #skew_list{len = Len - N, trees = drop_trees(N, Trees)};
nthtail(_N, #skew_list{len = _Len, trees = _Trees}) ->
    erlang:error(function_clause).

%% Skips whole trees, then splits one tree along the path to the new first
%% element. The result is what K calls of tl/1 would give, so it stays canonical.
drop_trees(0, Trees) -> Trees;
drop_trees(K, [{W, _T} | Rest]) when K >= W -> drop_trees(K - W, Rest);
drop_trees(K, [{W, T} | Rest]) -> drop_tree(W, K, T, Rest).

drop_tree(W, 0, T, Rest) ->
    [{W, T} | Rest];
drop_tree(W, K, {_X, L, R}, Rest) ->
    Half = W div 2,
    case K - 1 >= Half of
        true -> drop_tree(Half, K - 1 - Half, R, Rest);
        false -> drop_tree(Half, K - 1, L, [{Half, R} | Rest])
    end.

-doc """
Returns the elements as a plain list, in order. O(n).
""".
-spec to_list(skew_list(T)) -> [T].
to_list(#skew_list{len = _Len, trees = Trees}) -> to_list_spine(Trees).

to_list_spine([]) -> [];
to_list_spine([{W, T} | Rest]) -> to_list_tree(W, T, to_list_spine(Rest)).

to_list_tree(1, X, Acc) ->
    [X | Acc];
to_list_tree(W, {X, L, R}, Acc) ->
    Half = W div 2,
    [X | to_list_tree(Half, L, to_list_tree(Half, R, Acc))].

-doc """
Builds a skew list holding the elements of `L` in order. O(length(L)).

Raises `badarg` when `L` is not a proper list, as `erlang:length/1` does.
""".
-spec from_list([T]) -> skew_list(T).
from_list(L) ->
    _ = erlang:length(L),
    from_list_rev(lists_reverse(L, []), new()).

-doc """
Returns a skew list holding the elements of `S` in reverse order, as
`lists:reverse/1` does for plain lists. O(n).
""".
-spec reverse(skew_list(T)) -> skew_list(T).
reverse(#skew_list{len = _Len, trees = _Trees} = S) -> from_list_rev(to_list(S), new()).

-doc """
Returns a skew list holding the elements of `S1` followed by those of `S2`,
as `lists:append/2` does for plain lists. O(length(S1)).
""".
-spec append(skew_list(T), skew_list(T)) -> skew_list(T).
append(
    #skew_list{len = _Len1, trees = _Trees1} = S1, #skew_list{len = _Len2, trees = _Trees2} = S2
) ->
    from_list_rev(lists_reverse(to_list(S1), []), S2).

-doc """
Folds `F` over the elements of `S` from first to last, as `lists:foldl/3`
does: `F(X1, Acc)`, then `F(X2, Acc1)`, and so on. O(n) calls to `F`.

Raises `function_clause` when `F` is not a fun of arity 2, even for an empty
list. An exception raised by `F` passes through unchanged.
""".
-spec foldl(fun((T, A) -> A), A, skew_list(T)) -> A.
foldl(F, Acc, #skew_list{len = _Len, trees = Trees}) when is_function(F, 2) ->
    foldl_spine(F, Acc, Trees);
foldl(_F, _Acc, #skew_list{len = _Len, trees = _Trees}) ->
    erlang:error(function_clause).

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
""".
-spec foldr(fun((T, A) -> A), A, skew_list(T)) -> A.
foldr(F, Acc, #skew_list{len = _Len, trees = Trees}) when is_function(F, 2) ->
    foldr_spine(F, Acc, Trees);
foldr(_F, _Acc, #skew_list{len = _Len, trees = _Trees}) ->
    erlang:error(function_clause).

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
""".
-spec map(fun((T) -> U), skew_list(T)) -> skew_list(U).
map(F, #skew_list{len = Len, trees = Trees}) when is_function(F, 1) ->
    #skew_list{len = Len, trees = map_spine(F, Trees)};
map(_F, #skew_list{len = _Len, trees = _Trees}) ->
    erlang:error(function_clause).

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
""".
-spec filter(fun((T) -> boolean()), skew_list(T)) -> skew_list(T).
filter(Pred, #skew_list{len = _Len, trees = Trees}) when is_function(Pred, 1) ->
    Kept = filter_spine(Pred, Trees, []),
    from_list_rev(Kept, new());
filter(_Pred, #skew_list{len = _Len, trees = _Trees}) ->
    erlang:error(function_clause).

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
filter_keep(V, _X, _Kept) -> erlang:error({bad_filter, V}).

%% Builds from the end so every cons keeps the canonical shape.
from_list_rev([], S) -> S;
from_list_rev([X | Rest], S) -> from_list_rev(Rest, cons(X, S)).

%% Local reverse: this module calls no lists functions.
lists_reverse([], Acc) -> Acc;
lists_reverse([X | Rest], Acc) -> lists_reverse(Rest, [X | Acc]).
