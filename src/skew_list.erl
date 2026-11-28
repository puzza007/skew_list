-module(skew_list).
-moduledoc """
Okasaki's skew binary random-access list.

A persistent sequence with O(1) worst-case `cons`, `hd` and `tl`, and
O(log n) `nth`, `update` and `nthtail`. Positions are 1-based and argument
order follows `lists`.
""".

-export([new/0]).
-export_type([skew_list/0, skew_list/1]).

%% {skew_list, Len, Trees}. Trees is a list of {W, Tree} with sizes of the
%% form 2^k - 1, strictly increasing except that the first two may be equal.
%% A tree of size 1 is the bare element; a larger tree is {X, Left, Right}
%% with children of size W div 2. Elements are stored in preorder.
-opaque skew_list(T) :: {skew_list, non_neg_integer(), [{pos_integer(), tree(T)}]}.
-type skew_list() :: skew_list(term()).
-type tree(T) :: T | {T, tree(T), tree(T)}.

-doc """
Returns an empty skew list. O(1).

Oracle: `[]`.
""".
-spec new() -> skew_list(none()).
new() -> {skew_list, 0, []}.
