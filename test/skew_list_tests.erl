-module(skew_list_tests).
-include_lib("eunit/include/eunit.hrl").

%% Golden shapes: the exact term for each length.
new_shape_test() ->
    ?assertEqual({skew_list, 0, []}, skew_list:new()).

new_is_valid_test() ->
    ?assert(skew_list_laws:is_valid(skew_list:new())).

golden_shapes_test_() ->
    Cases = [
        {0, {skew_list, 0, []}},
        {1, {skew_list, 1, [{1, 1}]}},
        {2, {skew_list, 2, [{1, 1}, {1, 2}]}},
        {3, {skew_list, 3, [{3, {1, 2, 3}}]}},
        {4, {skew_list, 4, [{1, 1}, {3, {2, 3, 4}}]}},
        {7, {skew_list, 7, [{7, {1, {2, 3, 4}, {5, 6, 7}}}]}},
        {8, {skew_list, 8, [{1, 1}, {7, {2, {3, 4, 5}, {6, 7, 8}}}]}},
        {15,
            {skew_list, 15, [{15, {1, {2, {3, 4, 5}, {6, 7, 8}}, {9, {10, 11, 12}, {13, 14, 15}}}}]}}
    ],
    [?_assertEqual(Shape, skew_list:from_list(lists:seq(1, N))) || {N, Shape} <- Cases].

%% A 3-tuple element in a size-1 slot is an element, not a node.
tuple_element_test() ->
    S = skew_list:from_list([{a, b, c}, {d, e, f}]),
    ?assertEqual({a, b, c}, skew_list:hd(S)),
    ?assertEqual([{a, b, c}, {d, e, f}], skew_list:to_list(S)),
    ?assertEqual([{d, e, f}], skew_list:to_list(skew_list:tl(S))).

empty_raises_bif_badarg_test() ->
    ?assertError(badarg, skew_list:hd(skew_list:new())),
    ?assertError(badarg, skew_list:tl(skew_list:new())).

from_list_improper_test() ->
    ?assertError(badarg, skew_list:from_list([a | b])),
    ?assertError(badarg, skew_list:from_list(foo)).

non_skew_input_test_() ->
    [
        ?_assertError(function_clause, skew_list:cons(x, [])),
        ?_assertError(function_clause, skew_list:hd([a])),
        ?_assertError(function_clause, skew_list:tl([a])),
        ?_assertError(function_clause, skew_list:length([a])),
        ?_assertError(function_clause, skew_list:to_list([a])),
        ?_assertError(function_clause, skew_list:nth(1, [a])),
        ?_assertError(function_clause, skew_list:update(1, x, [a])),
        ?_assertError(function_clause, skew_list:nthtail(1, [a])),
        ?_assertError(function_clause, skew_list:reverse([a])),
        ?_assertError(function_clause, skew_list:append([a], skew_list:new())),
        ?_assertError(function_clause, skew_list:append(skew_list:new(), [a])),
        ?_assertError(function_clause, skew_list:foldl(fun(X, A) -> [X | A] end, [], [a])),
        ?_assertError(function_clause, skew_list:foldr(fun(X, A) -> [X | A] end, [], [a])),
        ?_assertError(function_clause, skew_list:map(fun(X) -> X end, [a])),
        ?_assertError(function_clause, skew_list:filter(fun(X) -> X end, [a])),
        ?_assertError(function_clause, skew_list:last([a])),
        ?_assertError(function_clause, skew_list:member(a, [a])),
        ?_assertError(function_clause, skew_list:all(fun is_atom/1, [a])),
        ?_assertError(function_clause, skew_list:any(fun is_atom/1, [a])),
        ?_assertError(function_clause, skew_list:sublist([a], 1)),
        ?_assertError(function_clause, skew_list:sublist([a], 1, 1)),
        ?_assertError(function_clause, skew_list:split(1, [a]))
    ].

%% CUJ 2: older versions stay valid.
persistence_test() ->
    S0 = skew_list:from_list(lists:seq(1, 1000)),
    S1 = skew_list:cons(0, S0),
    S2 = skew_list:tl(S0),
    ?assertEqual(lists:seq(1, 1000), skew_list:to_list(S0)),
    ?assertEqual([0 | lists:seq(1, 1000)], skew_list:to_list(S1)),
    ?assertEqual(lists:seq(2, 1000), skew_list:to_list(S2)).

%% Every entry in the frozen table raises its value on every release.
frozen_exceptions_test_() ->
    [
        {atom_to_list(Case), ?_assertError(Reason, apply(skew_list, Export, Args))}
     || {Export, Case, Args, {error, Reason}, _Source} <- frozen()
    ].

%% On the pinned release the frozen values must equal the live oracle.
frozen_matches_pinned_oracle_test_() ->
    case skew_list_pin:is_pinned() of
        false ->
            [];
        true ->
            [
                {atom_to_list(Case), ?_assertError(Reason, oracle(Export, Args))}
             || {Export, Case, Args, {error, Reason}, _Source} <- frozen()
            ]
    end.

frozen() ->
    {ok, Entries} = file:consult("test/skew_list_exceptions.eterm"),
    Entries.

%% The plain-list call each export mirrors; extended as exports are added.
oracle(nth, [N, S]) -> lists:nth(N, skew_list:to_list(S));
oracle(nthtail, [N, S]) -> lists:nthtail(N, skew_list:to_list(S));
oracle(update, [N, X, S]) -> skew_list_laws:ref_update(N, X, skew_list:to_list(S));
oracle(Export, _Args) -> error({no_oracle, Export}).

nth_update_test() ->
    L = lists:seq(1, 100),
    S = skew_list:from_list(L),
    ?assertEqual(L, [skew_list:nth(I, S) || I <- L]),
    S2 = skew_list:update(50, x, S),
    ?assertEqual(lists:sublist(L, 49) ++ [x | lists:nthtail(50, L)], skew_list:to_list(S2)),
    ?assertEqual(50, skew_list:nth(50, S)).

%% nthtail(K, S) is what K calls of tl/1 give, including its exact shape.
nthtail_is_repeated_tl_test() ->
    S = skew_list:from_list(lists:seq(1, 40)),
    Tl = fun(K) -> lists:foldl(fun(_, Acc) -> skew_list:tl(Acc) end, S, lists:seq(1, K)) end,
    [?assertEqual(Tl(K), skew_list:nthtail(K, S)) || K <- lists:seq(0, 40)],
    ?assertEqual(S, skew_list:nthtail(0, S)).

reverse_test_() ->
    [
        ?_assertEqual(
            skew_list:from_list(lists:reverse(lists:seq(1, N))),
            skew_list:reverse(skew_list:from_list(lists:seq(1, N)))
        )
     || N <- [0, 1, 2, 3, 4, 7, 15, 40]
    ].

append_test_() ->
    [
        ?_assertEqual(
            skew_list:from_list(lists:seq(1, N) ++ lists:seq(101, 100 + M)),
            skew_list:append(
                skew_list:from_list(lists:seq(1, N)), skew_list:from_list(lists:seq(101, 100 + M))
            )
        )
     || N <- [0, 1, 3, 7, 15], M <- [0, 1, 2, 4, 15]
    ].

foldl_test_() ->
    S = skew_list:from_list(lists:seq(1, 20)),
    Cons = fun(X, A) -> [X | A] end,
    [
        ?_assertEqual(lists:reverse(lists:seq(1, 20)), skew_list:foldl(Cons, [], S)),
        ?_assertEqual(acc, skew_list:foldl(Cons, acc, skew_list:new())),
        %% Fun guard first, as lists:foldl/3: even on an empty list.
        ?_assertError(function_clause, skew_list:foldl(not_a_fun, acc, skew_list:new())),
        ?_assertError(function_clause, skew_list:foldl(fun(X) -> X end, acc, S)),
        ?_assertError(
            function_clause, skew_list:foldl(fun skew_list_laws:sample_id/1, acc, skew_list:new())
        ),
        ?_assertThrow({sample, 1}, skew_list:foldl(fun skew_list_laws:sample_throw2/2, acc, S)),
        ?_assertError({sample, 1}, skew_list:foldl(fun skew_list_laws:sample_raise2/2, acc, S)),
        ?_assertExit({sample, 1}, skew_list:foldl(fun skew_list_laws:sample_exit2/2, acc, S))
    ].

foldr_test_() ->
    S = skew_list:from_list(lists:seq(1, 20)),
    Cons = fun(X, A) -> [X | A] end,
    [
        ?_assertEqual(lists:seq(1, 20), skew_list:foldr(Cons, [], S)),
        ?_assertEqual(acc, skew_list:foldr(Cons, acc, skew_list:new())),
        ?_assertError(function_clause, skew_list:foldr(not_a_fun, acc, skew_list:new())),
        ?_assertError(function_clause, skew_list:foldr(fun(X) -> X end, acc, S)),
        %% foldr calls F on the last element first.
        ?_assertThrow({sample, 20}, skew_list:foldr(fun skew_list_laws:sample_throw2/2, acc, S)),
        ?_assertError({sample, 20}, skew_list:foldr(fun skew_list_laws:sample_raise2/2, acc, S)),
        ?_assertExit({sample, 20}, skew_list:foldr(fun skew_list_laws:sample_exit2/2, acc, S))
    ].

map_test_() ->
    Id = fun skew_list_laws:sample_id/1,
    S = skew_list:from_list(lists:seq(1, 20)),
    [
        %% map keeps the tree shapes: mapping identity returns the same term.
        ?_assertEqual(
            skew_list:from_list(lists:seq(1, N)),
            skew_list:map(Id, skew_list:from_list(lists:seq(1, N)))
        )
     || N <- [0, 1, 3, 4, 7, 15]
    ] ++
        [
            ?_assertEqual(
                skew_list:from_list([X * 2 || X <- lists:seq(1, 20)]),
                skew_list:map(fun(X) -> X * 2 end, S)
            ),
            ?_assertError(function_clause, skew_list:map(not_a_fun, skew_list:new())),
            ?_assertError(function_clause, skew_list:map(fun(X, _) -> X end, S)),
            ?_assertThrow({sample, 1}, skew_list:map(fun skew_list_laws:sample_throw/1, S)),
            ?_assertError({sample, 1}, skew_list:map(fun skew_list_laws:sample_raise/1, S))
        ].

filter_test_() ->
    S = skew_list:from_list(lists:seq(1, 20)),
    Even = fun(X) -> X rem 2 =:= 0 end,
    [
        ?_assertEqual(skew_list:from_list(lists:seq(2, 20, 2)), skew_list:filter(Even, S)),
        ?_assertEqual(skew_list:new(), skew_list:filter(fun(_) -> false end, S)),
        ?_assertEqual(S, skew_list:filter(fun(_) -> true end, S)),
        ?_assertError(function_clause, skew_list:filter(not_a_fun, skew_list:new())),
        ?_assertError(function_clause, skew_list:filter(fun(X, _) -> X end, S)),
        %% Pinned on OTP 29.1.3.
        ?_assertError(
            {bad_filter, 'maybe'}, skew_list:filter(fun skew_list_laws:sample_maybe/1, S)
        ),
        ?_assertThrow({sample, 1}, skew_list:filter(fun skew_list_laws:sample_throw/1, S))
    ].

last_test_() ->
    [
        ?_assertEqual(N, skew_list:last(skew_list:from_list(lists:seq(1, N))))
     || N <- lists:seq(1, 40)
    ] ++
        [?_assertError(function_clause, skew_list:last(skew_list:new()))].

member_test_() ->
    S = skew_list:from_list(lists:seq(1, 40)),
    [?_assert(skew_list:member(N, S)) || N <- lists:seq(1, 40)] ++
        [
            ?_assertNot(skew_list:member(0, S)),
            %% =:=, not ==.
            ?_assertNot(skew_list:member(1.0, S)),
            ?_assertNot(skew_list:member(x, skew_list:new()))
        ].

all_any_test_() ->
    S = skew_list:from_list(lists:seq(1, 20)),
    E = skew_list:new(),
    Maybe = fun skew_list_laws:sample_maybe/1,
    [
        ?_assert(skew_list:all(fun is_integer/1, S)),
        ?_assertNot(skew_list:all(fun(X) -> X < 20 end, S)),
        ?_assert(skew_list:all(fun is_atom/1, E)),
        ?_assert(skew_list:any(fun(X) -> X =:= 20 end, S)),
        ?_assertNot(skew_list:any(fun is_atom/1, S)),
        ?_assertNot(skew_list:any(fun is_integer/1, E)),
        ?_assertError(function_clause, skew_list:all(not_a_fun, E)),
        ?_assertError(function_clause, skew_list:any(fun(X, _) -> X end, E)),
        %% Pinned on OTP 29.1.3.
        ?_assertError({case_clause, 'maybe'}, skew_list:all(Maybe, S)),
        ?_assertError({case_clause, 'maybe'}, skew_list:any(Maybe, S))
    ].

slicing_test_() ->
    L = lists:seq(1, 20),
    S = skew_list:from_list(L),
    Same = fun(Skew, List) -> ?_assertEqual(List, skew_list:to_list(Skew)) end,
    [Same(skew_list:sublist(S, N), lists:sublist(L, N)) || N <- [0, 1, 7, 20, 25]] ++
        [
            Same(skew_list:sublist(S, B, N), lists:sublist(L, B, N))
         || B <- [1, 2, 15, 20, 21, 22, 30], N <- [0, 3, 25]
        ] ++
        [
            ?_assertEqual(
                {lists:sublist(L, N), lists:nthtail(N, L)},
                begin
                    {P, Q} = skew_list:split(N, S),
                    {skew_list:to_list(P), skew_list:to_list(Q)}
                end
            )
         || N <- [0, 1, 7, 20]
        ] ++
        [
            ?_assertError(function_clause, skew_list:sublist(S, -1)),
            ?_assertError(function_clause, skew_list:sublist(S, 0, 2)),
            ?_assertError(function_clause, skew_list:sublist(S, 2, -1)),
            %% Past the end: empty whatever Len is, as lists:sublist/3 on 29.1.3.
            ?_assertEqual(skew_list:new(), skew_list:sublist(S, 22, -1)),
            ?_assertError(badarg, skew_list:split(21, S)),
            ?_assertError(badarg, skew_list:split(-1, S))
        ].

duplicate_test_() ->
    [
        ?_assertEqual(skew_list:from_list(lists:duplicate(N, x)), skew_list:duplicate(N, x))
     || N <- lists:seq(0, 70)
    ] ++
        [
            ?_assertError(function_clause, skew_list:duplicate(-1, x)),
            ?_assertError(function_clause, skew_list:duplicate(1.0, x)),
            %% Shared subtrees: a million copies take a few hundred words.
            ?_assert(erts_debug:size(skew_list:duplicate(1000000, x)) < 1000)
        ].

zip_test_() ->
    Z = fun(N) ->
        A = lists:seq(1, N),
        B = [{b, X} || X <- A],
        skew_list:to_list(skew_list:zip(skew_list:from_list(A), skew_list:from_list(B))) =:=
            lists:zip(A, B)
    end,
    [?_assert(Z(N)) || N <- lists:seq(0, 40)] ++
        [?_assertError(function_clause, skew_list:zip(skew_list:from_list([1]), skew_list:new()))].

unzip_test_() ->
    U = fun(N) ->
        Ps = [{X, -X} || X <- lists:seq(1, N)],
        {A, B} = skew_list:unzip(skew_list:from_list(Ps)),
        {skew_list:to_list(A), skew_list:to_list(B)} =:= lists:unzip(Ps)
    end,
    [?_assert(U(N)) || N <- lists:seq(0, 40)] ++
        [
            ?_assertError(function_clause, skew_list:unzip(skew_list:from_list([{1, 2}, x]))),
            %% A 3-tuple leaf whose first element is a pair is still not a pair.
            ?_assertError(function_clause, skew_list:unzip(skew_list:from_list([{{1, 2}, a, b}])))
        ].

mapfold_test_() ->
    L = lists:seq(1, 20),
    S = skew_list:from_list(L),
    F = fun(X, A) -> {X * 2, A + X} end,
    Run = fun(M) ->
        {T, A} = skew_list:M(F, 0, S),
        {skew_list:to_list(T), A}
    end,
    [
        ?_assertEqual(lists:mapfoldl(F, 0, L), Run(mapfoldl)),
        ?_assertEqual(lists:mapfoldr(F, 0, L), Run(mapfoldr)),
        ?_assertError(function_clause, skew_list:mapfoldl(not_a_fun, 0, skew_list:new())),
        ?_assertError(function_clause, skew_list:mapfoldr(fun(X) -> X end, 0, S)),
        ?_assertError({badmatch, 'maybe'}, skew_list:mapfoldl(fun(_, _) -> 'maybe' end, 0, S)),
        ?_assertError({badmatch, 'maybe'}, skew_list:mapfoldr(fun(_, _) -> 'maybe' end, 0, S))
    ].

%% Every export has docs, and ct_doctest runs every example in them;
%% missing_tests set to [] fails if a documented function has no example.
%% ct_doctest ships with common_test from OTP 29, so older releases skip
%% the examples, and a 29+ install without common_test fails.
doctest_test_() ->
    Docs = [{N, A} || {{function, N, A}, _, _, D, _} <- docs(), is_map(D)],
    Exports = [E || {N, _} = E <- skew_list:module_info(exports), N =/= module_info],
    Undocumented = ?_assertEqual([], Exports -- Docs),
    case list_to_integer(erlang:system_info(otp_release)) >= 29 of
        true ->
            [Undocumented, ?_assertEqual(ok, ct_doctest:module(skew_list, [{missing_tests, []}]))];
        false ->
            [Undocumented]
    end.

%% Read from the .beam file: before OTP 28, code:get_doc/1 returns
%% {error, cover_compiled} under `rebar3 eunit --cover`.
docs() ->
    Beam = code:where_is_file("skew_list.beam"),
    {ok, {skew_list, [{"Docs", Bin}]}} = beam_lib:chunks(Beam, ["Docs"]),
    {docs_v1, _, _, _, _, _, Docs} = binary_to_term(Bin),
    Docs.
