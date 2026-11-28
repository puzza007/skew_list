-module(skew_list_tests).
-include_lib("eunit/include/eunit.hrl").

%% Golden shapes: the exact term for each length.
new_shape_test() ->
    ?assertEqual({skew_list, 0, []}, skew_list:new()).

new_is_valid_test() ->
    ?assert(skew_list_laws:is_valid(skew_list:new())).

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
oracle(Export, _Args) -> error({no_oracle, Export}).
