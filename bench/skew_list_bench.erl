-module(skew_list_bench).
-moduledoc """
Benchmarks skew_list against plain lists, array and queue.

Run with `rebar3 as bench shell` and `skew_list_bench:run().` Prints a
Markdown table of nanoseconds per operation and words of memory.
`skew_list_bench:run_tier4().` prints the Tier 4 functions next to the same
operation on a plain list. `skew_list_bench:run_tier3().` prints the Tier 3 functions next to the same
operation on a plain list. `skew_list_bench:run_tier2().` prints the Tier 2
functions next to the
route through `lists`: `to_list/1`, the `lists` function, then
`from_list/1` where the result is a skew list.
""".
-export([run/0, run/1, run_tier2/0, run_tier2/1, run_tier3/0, run_tier3/1, run_tier4/0, run_tier4/1]).

-define(SIZES, [16, 64, 256, 1024, 4096, 16384, 65536, 1000000]).

run() -> run(?SIZES).

run(Sizes) ->
    io:format(
        "| n | nth list | nth array | nth skew | update list | update array | update skew | "
        "cons+tl list | cons+tl queue | cons+tl skew | words list | words array | words skew |~n"
    ),
    io:format("| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |~n"),
    [row(N) || N <- Sizes],
    ok.

row(N) ->
    L = lists:seq(1, N),
    A = array:from_list(L),
    S = skew_list:from_list(L),
    Q = queue:from_list(L),
    rand:seed(exsss, {1, 2, 3}),
    Ops = max(20, min(20000, 2000000 div N)),
    Is = [rand:uniform(N) || _ <- lists:seq(1, Ops)],
    NthL = per_op(fun() -> [lists:nth(I, L) || I <- Is] end, Ops),
    NthA = per_op(fun() -> [array:get(I - 1, A) || I <- Is] end, Ops),
    NthS = per_op(fun() -> [skew_list:nth(I, S) || I <- Is] end, Ops),
    UpdL = per_op(fun() -> [set_nth(I, x, L) || I <- Is] end, Ops),
    UpdA = per_op(fun() -> [array:set(I - 1, x, A) || I <- Is] end, Ops),
    UpdS = per_op(fun() -> [skew_list:update(I, x, S) || I <- Is] end, Ops),
    ConsL = per_op(fun() -> loop(Ops, L, fun(X) -> tl([0 | X]) end) end, Ops),
    ConsQ = per_op(fun() -> loop(Ops, Q, fun(X) -> queue:drop(queue:in_r(0, X)) end) end, Ops),
    ConsS = per_op(
        fun() -> loop(Ops, S, fun(X) -> skew_list:tl(skew_list:cons(0, X)) end) end, Ops
    ),
    io:format(
        "| ~b | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~b | ~b | ~b |~n",
        [N | [fmt(V) || V <- [NthL, NthA, NthS, UpdL, UpdA, UpdS, ConsL, ConsQ, ConsS]]] ++
            [erts_debug:flat_size(L), erts_debug:flat_size(A), erts_debug:flat_size(S)]
    ).

run_tier2() -> run_tier2(?SIZES).

run_tier2(Sizes) ->
    io:format(
        "| n | foldl skew | foldl via lists | foldr skew | foldr via lists | map skew | map via lists | "
        "filter skew | filter via lists | append skew | append via lists | prepend skew | prepend via lists | "
        "reverse skew | reverse via lists |~n"
    ),
    io:format(
        "| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |~n"
    ),
    [row_tier2(N) || N <- Sizes],
    ok.

row_tier2(N) ->
    S = skew_list:from_list(lists:seq(1, N)),
    T = skew_list:from_list(lists:seq(1, 16)),
    Add = fun(X, A) -> X + A end,
    Inc = fun(X) -> X + 1 end,
    Odd = fun(X) -> X rem 2 =:= 1 end,
    Ops = max(5, 2000000 div N),
    Via = fun(F) -> skew_list:from_list(F(skew_list:to_list(S))) end,
    Times = [
        per_op(fun() -> rep(Ops, fun() -> skew_list:foldl(Add, 0, S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:foldl(Add, 0, skew_list:to_list(S)) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:foldr(Add, 0, S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:foldr(Add, 0, skew_list:to_list(S)) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:map(Inc, S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> Via(fun(L) -> lists:map(Inc, L) end) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:filter(Odd, S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> Via(fun(L) -> lists:filter(Odd, L) end) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:append(S, T) end) end, Ops),
        per_op(
            fun() ->
                rep(Ops, fun() ->
                    skew_list:from_list(skew_list:to_list(S) ++ skew_list:to_list(T))
                end)
            end,
            Ops
        ),
        per_op(fun() -> rep(Ops, fun() -> skew_list:append(T, S) end) end, Ops),
        per_op(
            fun() ->
                rep(Ops, fun() ->
                    skew_list:from_list(skew_list:to_list(T) ++ skew_list:to_list(S))
                end)
            end,
            Ops
        ),
        per_op(fun() -> rep(Ops, fun() -> skew_list:reverse(S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> Via(fun lists:reverse/1) end) end, Ops)
    ],
    io:format(
        "| ~b | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s |~n", [
            N | [fmt(V) || V <- Times]
        ]
    ).

run_tier3() -> run_tier3(?SIZES).

run_tier3(Sizes) ->
    io:format(
        "| n | last list | last skew | sublist list | sublist skew | split list | split skew | "
        "duplicate list | duplicate skew | member list | member skew | words duplicate list | "
        "words duplicate skew |~n"
    ),
    io:format("| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |~n"),
    [row_tier3(N) || N <- Sizes],
    ok.

%% sublist takes 16 elements from the middle; split cuts in half; member
%% searches for a missing element, the worst case for both. Memory for the
%% plain list is flat_size/1 (it shares nothing; size/1 is slow on long lists).
row_tier3(N) ->
    L = lists:seq(1, N),
    S = skew_list:from_list(L),
    Mid = max(1, N div 2),
    Ops = max(5, 2000000 div N),
    Times = [
        per_op(fun() -> rep(Ops, fun() -> lists:last(L) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:last(S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:sublist(L, Mid, 16) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:sublist(S, Mid, 16) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:split(Mid, L) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:split(Mid, S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:duplicate(N, x) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:duplicate(N, x) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:member(0, L) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:member(0, S) end) end, Ops)
    ],
    io:format(
        "| ~b | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~s | ~b | ~b |~n",
        [N | [fmt(V) || V <- Times]] ++
            [
                erts_debug:flat_size(lists:duplicate(N, x)),
                erts_debug:size(skew_list:duplicate(N, x))
            ]
    ).

run_tier4() -> run_tier4(?SIZES).

run_tier4(Sizes) ->
    io:format(
        "| n | zip list | zip skew | unzip list | unzip skew | mapfoldl list | mapfoldl skew |~n"
    ),
    io:format("| --: | --: | --: | --: | --: | --: | --: |~n"),
    [row_tier4(N) || N <- Sizes],
    ok.

row_tier4(N) ->
    L = lists:seq(1, N),
    S = skew_list:from_list(L),
    Ps = lists:zip(L, L),
    SP = skew_list:from_list(Ps),
    F = fun(X, A) -> {X + 1, A + X} end,
    Ops = max(5, 2000000 div N),
    Times = [
        per_op(fun() -> rep(Ops, fun() -> lists:zip(L, L) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:zip(S, S) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:unzip(Ps) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:unzip(SP) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> lists:mapfoldl(F, 0, L) end) end, Ops),
        per_op(fun() -> rep(Ops, fun() -> skew_list:mapfoldl(F, 0, S) end) end, Ops)
    ],
    io:format("| ~b | ~s | ~s | ~s | ~s | ~s | ~s |~n", [N | [fmt(V) || V <- Times]]).

rep(0, _F) ->
    ok;
rep(K, F) ->
    _ = F(),
    rep(K - 1, F).

%% Replaces position I of a plain list, the way callers do without skew_list.
set_nth(I, X, L) ->
    {Front, [_ | Back]} = lists:split(I - 1, L),
    Front ++ [X | Back].

loop(0, Acc, _F) -> Acc;
loop(K, Acc, F) -> loop(K - 1, F(Acc), F).

%% Best of three runs, in nanoseconds per operation.
per_op(Fun, Ops) ->
    _ = Fun(),
    lists:min([timed(Fun) || _ <- [1, 2, 3]]) / Ops.

timed(Fun) ->
    T0 = erlang:monotonic_time(nanosecond),
    _ = Fun(),
    erlang:monotonic_time(nanosecond) - T0.

fmt(Ns) when Ns >= 1000000 -> io_lib:format("~.1f ms", [Ns / 1000000]);
fmt(Ns) when Ns >= 1000 -> io_lib:format("~.1f µs", [Ns / 1000]);
fmt(Ns) -> io_lib:format("~b ns", [round(Ns)]).
