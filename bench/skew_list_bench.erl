-module(skew_list_bench).
-moduledoc """
Benchmarks skew_list against plain lists, array and queue.

Run with `rebar3 as bench shell` and `skew_list_bench:run().` Prints a
Markdown table of nanoseconds per operation and words of memory.
""".
-export([run/0, run/1]).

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
