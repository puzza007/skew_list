-module(prop_skew_list).
-include_lib("proper/include/proper.hrl").

%% One property per law, calling the same predicates the proofs use.
%% `_raises_like_` properties check only when skew_list_pin:is_pinned/0.

prop_new_matches_list() ->
    ?FORALL(_, return(ok), skew_list_laws:new_matches_list_ensures()).

prop_new_preserves_valid() ->
    ?FORALL(_, return(ok), skew_list_laws:new_preserves_valid_ensures()).

%% Skew lists are built only through public operations: from_list/1, then a
%% sequence of cons/2 and tl/1 steps.
skew() ->
    ?LET(
        {L, Ops},
        {list(elem()), list(oneof([{cons, elem()}, tl]))},
        run(Ops, skew_list:from_list(L))
    ).

run([], S) ->
    S;
run([{cons, X} | Ops], S) ->
    run(Ops, skew_list:cons(X, S));
run([tl | Ops], S) ->
    case skew_list:length(S) of
        0 -> run(Ops, S);
        _ -> run(Ops, skew_list:tl(S))
    end.

%% Pairs that are sometimes equal.
skew_pair() ->
    oneof([{skew(), skew()}, ?LET(S, skew(), {S, skew_list:from_list(skew_list:to_list(S))})]).

%% A fixed set of atoms: atom() makes new ones, and the atom table is never
%% collected, so 10,000 cases per property would exhaust it.
elem() ->
    oneof([
        integer(),
        elements([a, b, c, true, false, 'maybe', undefined]),
        {integer(), integer(), integer()},
        list(integer())
    ]).

%% A law without a requires predicate holds for every input.
check(Req, Ens, Args) ->
    {module, _} = code:ensure_loaded(skew_list_laws),
    Applies =
        not erlang:function_exported(skew_list_laws, Req, length(Args)) orelse
            apply(skew_list_laws, Req, Args),
    case Applies of
        true -> apply(skew_list_laws, Ens, Args);
        false -> true
    end.

law(Law, Args) ->
    Base = atom_to_list(Law),
    check(list_to_atom(Base ++ "_requires"), list_to_atom(Base ++ "_ensures"), Args).

pinned_law(Law, Args) ->
    case skew_list_pin:is_pinned() of
        true -> law(Law, Args);
        false -> true
    end.

prop_cons_matches_list() -> ?FORALL({X, S}, {elem(), skew()}, law(cons_matches_list, [X, S])).
prop_cons_preserves_valid() -> ?FORALL({X, S}, {elem(), skew()}, law(cons_preserves_valid, [X, S])).
prop_hd_matches_erlang() -> ?FORALL(S, skew(), law(hd_matches_erlang, [S])).
prop_hd_raises_like_erlang() -> ?FORALL(S, skew(), pinned_law(hd_raises_like_erlang, [S])).
prop_tl_matches_erlang() -> ?FORALL(S, skew(), law(tl_matches_erlang, [S])).
prop_tl_raises_like_erlang() -> ?FORALL(S, skew(), pinned_law(tl_raises_like_erlang, [S])).
prop_tl_preserves_valid() -> ?FORALL(S, skew(), law(tl_preserves_valid, [S])).
prop_length_matches_erlang() -> ?FORALL(S, skew(), law(length_matches_erlang, [S])).
prop_to_list_matches_list() -> ?FORALL(S, skew(), law(to_list_matches_list, [S])).
prop_from_list_matches_list() -> ?FORALL(L, list(elem()), law(from_list_matches_list, [L])).
prop_from_list_raises_like_erlang() ->
    ?FORALL(
        L,
        oneof([list(elem()), elem(), ?LET({H, T}, {elem(), integer()}, [H | T])]),
        pinned_law(from_list_raises_like_erlang, [L])
    ).
prop_from_list_preserves_valid() -> ?FORALL(L, list(elem()), law(from_list_preserves_valid, [L])).
%% Funs for the higher-order laws: the samples Lynx proves over, plus
%% generated pure closures and a non-fun.
fun2() ->
    oneof([
        oneof([F || F <- skew_list_laws:samples(), is_function(F, 2)]),
        ?LET(K, elem(), fun(X, A) -> {K, X, A} end),
        ?LET(K, elem(), fun(X, A) -> [X, K | A] end),
        ?LET(K, elem(), fun(X, A) ->
            case X =:= K of
                true -> throw(K);
                false -> A
            end
        end),
        fun(X) -> X end,
        not_a_fun
    ]).

prop_foldl_matches_lists() ->
    ?FORALL({F, Acc, S}, {fun2(), elem(), skew()}, law(foldl_matches_lists, [F, Acc, S])).
prop_foldl_raises_like_lists() ->
    ?FORALL(
        {F, Acc, S}, {fun2(), elem(), skew()}, pinned_law(foldl_raises_like_lists, [F, Acc, S])
    ).

prop_foldr_matches_lists() ->
    ?FORALL({F, Acc, S}, {fun2(), elem(), skew()}, law(foldr_matches_lists, [F, Acc, S])).
prop_foldr_raises_like_lists() ->
    ?FORALL(
        {F, Acc, S}, {fun2(), elem(), skew()}, pinned_law(foldr_raises_like_lists, [F, Acc, S])
    ).

fun1() ->
    oneof([
        oneof([F || F <- skew_list_laws:samples(), is_function(F, 1)]),
        ?LET(K, elem(), fun(X) -> {K, X} end),
        ?LET(K, elem(), fun(X) ->
            case X =:= K of
                true -> throw(K);
                false -> X
            end
        end),
        fun(X, _) -> X end,
        not_a_fun
    ]).

prop_map_matches_lists() ->
    ?FORALL({F, S}, {fun1(), skew()}, law(map_matches_lists, [F, S])).
prop_map_raises_like_lists() ->
    ?FORALL({F, S}, {fun1(), skew()}, pinned_law(map_raises_like_lists, [F, S])).
prop_map_preserves_valid() ->
    ?FORALL({F, S}, {fun1(), skew()}, law(map_preserves_valid, [F, S])).

pred() ->
    oneof([
        fun1(),
        ?LET(K, elem(), fun(X) -> X > K end),
        fun erlang:is_integer/1
    ]).

prop_filter_matches_lists() ->
    ?FORALL({F, S}, {pred(), skew()}, law(filter_matches_lists, [F, S])).
prop_filter_raises_like_lists() ->
    ?FORALL({F, S}, {pred(), skew()}, pinned_law(filter_raises_like_lists, [F, S])).
prop_filter_preserves_valid() ->
    ?FORALL({F, S}, {pred(), skew()}, law(filter_preserves_valid, [F, S])).

%% Call recording, backing the Order guarantee: an effectful F logs every call
%% in the process dictionary and may stop at element K by raising. The trace and
%% the outcome must equal those of the live lists function.
recorder(Stop, Class) ->
    fun(X, A) ->
        put(trace, [{X, A} | get(trace)]),
        case X =:= Stop of
            true -> erlang:raise(Class, {stop, X}, []);
            false -> {X, A}
        end
    end.

traced(Run) ->
    put(trace, []),
    Out =
        try Run() of
            V -> {ok, V}
        catch
            C:R -> {C, R}
        end,
    {Out, lists:reverse(erase(trace))}.

sized_seq() -> ?LET(N, range(0, 64), lists:seq(1, N)).

%% Mk(Stop, Class) builds the recording fun; Skew and Lists run it over the
%% skew list and the plain list. Sizes 0 to 64 cover every spine shape.
call_order(Mk, Classes, Skew, Lists) ->
    ?FORALL(
        {L, Stop, Class},
        {sized_seq(), range(0, 65), oneof(Classes)},
        begin
            F = Mk(Stop, Class),
            S = skew_list:from_list(L),
            traced(fun() -> Skew(F, S) end) =:= traced(fun() -> Lists(F, L) end)
        end
    ).

-define(RAISES, [error, throw, exit]).

prop_foldl_call_order() ->
    call_order(
        fun recorder/2, ?RAISES, fun(F, S) -> skew_list:foldl(F, start, S) end, fun(F, L) ->
            lists:foldl(F, start, L)
        end
    ).
prop_foldr_call_order() ->
    call_order(
        fun recorder/2, ?RAISES, fun(F, S) -> skew_list:foldr(F, start, S) end, fun(F, L) ->
            lists:foldr(F, start, L)
        end
    ).
prop_map_call_order() ->
    call_order(
        fun recorder1/2,
        ?RAISES,
        fun(F, S) -> skew_list:to_list(skew_list:map(F, S)) end,
        fun lists:map/2
    ).
%% Records each call and returns Default, except at Stop: the decisive value
%% (not Default), a non-boolean, or a raise.
recorder_bool(Default) ->
    fun(Stop, Class) ->
        fun(X) ->
            put(trace, [X | get(trace)]),
            case {X =:= Stop, Class} of
                {true, decide} -> not Default;
                {true, bad} -> 'maybe';
                {true, _} -> erlang:raise(Class, {stop, X}, []);
                {false, _} -> Default
            end
        end
    end.

prop_all_call_order() ->
    call_order(recorder_bool(true), [decide, bad | ?RAISES], fun skew_list:all/2, fun lists:all/2).
prop_any_call_order() ->
    call_order(recorder_bool(false), [decide, bad | ?RAISES], fun skew_list:any/2, fun lists:any/2).

%% Records each call and returns a pair, except at Stop: a non-pair or a raise.
recorder_pair(Stop, Class) ->
    fun(X, A) ->
        put(trace, [{X, A} | get(trace)]),
        case {X =:= Stop, Class} of
            {true, bad} -> 'maybe';
            {true, _} -> erlang:raise(Class, {stop, X}, []);
            {false, _} -> {{X}, [X | A]}
        end
    end.

mapfold_run(Fun) ->
    fun(F, S) ->
        {T, A} = Fun(F, [], S),
        {skew_list:to_list(T), A}
    end.

prop_mapfoldl_call_order() ->
    call_order(fun recorder_pair/2, [bad | ?RAISES], mapfold_run(fun skew_list:mapfoldl/3), fun(
        F, L
    ) ->
        lists:mapfoldl(F, [], L)
    end).
prop_mapfoldr_call_order() ->
    call_order(fun recorder_pair/2, [bad | ?RAISES], mapfold_run(fun skew_list:mapfoldr/3), fun(
        F, L
    ) ->
        lists:mapfoldr(F, [], L)
    end).

prop_filter_call_order() ->
    call_order(
        fun recorder_pred/2,
        [bad | ?RAISES],
        fun(F, S) -> skew_list:to_list(skew_list:filter(F, S)) end,
        fun lists:filter/2
    ).

recorder1(Stop, Class) ->
    F = recorder(Stop, Class),
    fun(X) -> F(X, none) end.

%% Records each call; keeps multiples of 3, raises at Stop, or returns a
%% non-boolean at Stop when Class is bad.
recorder_pred(Stop, Class) ->
    fun(X) ->
        put(trace, [X | get(trace)]),
        case {X =:= Stop, Class} of
            {true, bad} -> 'maybe';
            {true, _} -> erlang:raise(Class, {stop, X}, []);
            {false, _} -> X rem 3 =:= 0
        end
    end.

prop_last_matches_lists() -> ?FORALL(S, skew(), law(last_matches_lists, [S])).
prop_last_raises_like_lists() -> ?FORALL(S, skew(), pinned_law(last_raises_like_lists, [S])).

prop_member_matches_lists() ->
    ?FORALL({X, S}, {elem(), skew()}, law(member_matches_lists, [X, S])).

prop_all_matches_lists() -> ?FORALL({F, S}, {pred(), skew()}, law(all_matches_lists, [F, S])).
prop_all_raises_like_lists() ->
    ?FORALL({F, S}, {pred(), skew()}, pinned_law(all_raises_like_lists, [F, S])).
prop_any_matches_lists() -> ?FORALL({F, S}, {pred(), skew()}, law(any_matches_lists, [F, S])).
prop_any_raises_like_lists() ->
    ?FORALL({F, S}, {pred(), skew()}, pinned_law(any_raises_like_lists, [F, S])).

%% Positions around and past the ends, plus a non-integer.
slice_pos() -> oneof([range(-2, 70), 1.0, a]).

prop_sublist_matches_lists() ->
    ?FORALL({S, L}, {skew(), slice_pos()}, law(sublist_matches_lists, [S, L])).
prop_sublist_raises_like_lists() ->
    ?FORALL({S, L}, {skew(), slice_pos()}, pinned_law(sublist_raises_like_lists, [S, L])).
prop_sublist_preserves_valid() ->
    ?FORALL({S, L}, {skew(), slice_pos()}, law(sublist_preserves_valid, [S, L])).
prop_sublist_matches_lists_at() ->
    ?FORALL(
        {S, B, L}, {skew(), slice_pos(), slice_pos()}, law(sublist_matches_lists_at, [S, B, L])
    ).
prop_sublist_raises_like_lists_at() ->
    ?FORALL(
        {S, B, L},
        {skew(), slice_pos(), slice_pos()},
        pinned_law(sublist_raises_like_lists_at, [S, B, L])
    ).
prop_sublist_preserves_valid_at() ->
    ?FORALL(
        {S, B, L}, {skew(), slice_pos(), slice_pos()}, law(sublist_preserves_valid_at, [S, B, L])
    ).
prop_split_matches_lists() ->
    ?FORALL({N, S}, {slice_pos(), skew()}, law(split_matches_lists, [N, S])).
prop_split_raises_like_lists() ->
    ?FORALL({N, S}, {slice_pos(), skew()}, pinned_law(split_raises_like_lists, [N, S])).
prop_split_preserves_valid() ->
    ?FORALL({N, S}, {slice_pos(), skew()}, law(split_preserves_valid, [N, S])).

prop_duplicate_matches_lists() ->
    ?FORALL({N, X}, {slice_pos(), elem()}, law(duplicate_matches_lists, [N, X])).
prop_duplicate_raises_like_lists() ->
    ?FORALL({N, X}, {slice_pos(), elem()}, pinned_law(duplicate_raises_like_lists, [N, X])).
prop_duplicate_preserves_valid() ->
    ?FORALL({N, X}, {slice_pos(), elem()}, law(duplicate_preserves_valid, [N, X])).

%% Pairs of skew lists, half of them of equal length.
zip_pair() ->
    oneof([
        {skew(), skew()},
        ?LET(L, list(elem()), {skew_list:from_list(L), skew_list:from_list(lists:reverse(L))})
    ]).

prop_zip_matches_lists() -> ?FORALL({S1, S2}, zip_pair(), law(zip_matches_lists, [S1, S2])).
prop_zip_raises_like_lists() ->
    ?FORALL({S1, S2}, zip_pair(), pinned_law(zip_raises_like_lists, [S1, S2])).
prop_zip_preserves_valid() -> ?FORALL({S1, S2}, zip_pair(), law(zip_preserves_valid, [S1, S2])).

%% Mostly skew lists of pairs, sometimes with a non-pair element.
pairs_skew() ->
    oneof([
        ?LET(L, list({elem(), elem()}), skew_list:from_list(L)),
        ?LET({L, X}, {list({elem(), elem()}), elem()}, skew_list:from_list(L ++ [X])),
        skew()
    ]).

prop_unzip_matches_lists() -> ?FORALL(S, pairs_skew(), law(unzip_matches_lists, [S])).
prop_unzip_raises_like_lists() ->
    ?FORALL(S, pairs_skew(), pinned_law(unzip_raises_like_lists, [S])).
prop_unzip_preserves_valid() -> ?FORALL(S, pairs_skew(), law(unzip_preserves_valid, [S])).

%% Funs for mapfoldl/3 and mapfoldr/3: mostly returning pairs.
fun2_pair() ->
    oneof([
        fun2(),
        ?LET(K, elem(), fun(X, A) -> {{K, X}, [X | A]} end),
        fun skew_list_laws:sample_pair2/2
    ]).

prop_mapfoldl_matches_lists() ->
    ?FORALL({F, A, S}, {fun2_pair(), elem(), skew()}, law(mapfoldl_matches_lists, [F, A, S])).
prop_mapfoldl_raises_like_lists() ->
    ?FORALL(
        {F, A, S}, {fun2_pair(), elem(), skew()}, pinned_law(mapfoldl_raises_like_lists, [F, A, S])
    ).
prop_mapfoldl_preserves_valid() ->
    ?FORALL({F, A, S}, {fun2_pair(), elem(), skew()}, law(mapfoldl_preserves_valid, [F, A, S])).
prop_mapfoldr_matches_lists() ->
    ?FORALL({F, A, S}, {fun2_pair(), elem(), skew()}, law(mapfoldr_matches_lists, [F, A, S])).
prop_mapfoldr_raises_like_lists() ->
    ?FORALL(
        {F, A, S}, {fun2_pair(), elem(), skew()}, pinned_law(mapfoldr_raises_like_lists, [F, A, S])
    ).
prop_mapfoldr_preserves_valid() ->
    ?FORALL({F, A, S}, {fun2_pair(), elem(), skew()}, law(mapfoldr_preserves_valid, [F, A, S])).

prop_append_matches_lists() ->
    ?FORALL({S1, S2}, {skew(), skew()}, law(append_matches_lists, [S1, S2])).
prop_append_preserves_valid() ->
    ?FORALL({S1, S2}, {skew(), skew()}, law(append_preserves_valid, [S1, S2])).
prop_reverse_matches_lists() -> ?FORALL(S, skew(), law(reverse_matches_lists, [S])).
prop_reverse_preserves_valid() -> ?FORALL(S, skew(), law(reverse_preserves_valid, [S])).
prop_equal_iff_elements_equal() ->
    ?FORALL({S1, S2}, skew_pair(), law(equal_iff_elements_equal, [S1, S2])).
prop_obs_hd_cons() -> ?FORALL({X, S}, {elem(), skew()}, law(obs_hd_cons, [X, S])).
prop_obs_tl_cons() -> ?FORALL({X, S}, {elem(), skew()}, law(obs_tl_cons, [X, S])).
prop_obs_length_cons() -> ?FORALL({X, S}, {elem(), skew()}, law(obs_length_cons, [X, S])).

pos() -> oneof([integer(-2, 40), float(), atom()]).

prop_nth_matches_lists() -> ?FORALL({N, S}, {pos(), skew()}, law(nth_matches_lists, [N, S])).
prop_nth_raises_like_lists() ->
    ?FORALL({N, S}, {pos(), skew()}, pinned_law(nth_raises_like_lists, [N, S])).
prop_update_matches_ref_update() ->
    ?FORALL({N, X, S}, {pos(), elem(), skew()}, law(update_matches_ref_update, [N, X, S])).
prop_update_raises_like_ref_update() ->
    ?FORALL(
        {N, X, S}, {pos(), elem(), skew()}, pinned_law(update_raises_like_ref_update, [N, X, S])
    ).
prop_update_preserves_valid() ->
    ?FORALL({N, X, S}, {pos(), elem(), skew()}, law(update_preserves_valid, [N, X, S])).
prop_obs_nth_1_is_hd() -> ?FORALL(S, skew(), law(obs_nth_1_is_hd, [S])).

prop_nthtail_matches_lists() ->
    ?FORALL({N, S}, {pos(), skew()}, law(nthtail_matches_lists, [N, S])).
prop_nthtail_raises_like_lists() ->
    ?FORALL({N, S}, {pos(), skew()}, pinned_law(nthtail_raises_like_lists, [N, S])).
prop_nthtail_preserves_valid() ->
    ?FORALL({N, S}, {pos(), skew()}, law(nthtail_preserves_valid, [N, S])).
