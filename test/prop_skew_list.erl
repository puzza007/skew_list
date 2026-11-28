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

elem() -> oneof([integer(), atom(), {integer(), integer(), integer()}, list(integer())]).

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
