-module(prop_skew_list).
-include_lib("proper/include/proper.hrl").

%% One property per law, calling the same predicates the proofs use.
%% `_raises_like_` properties check only when skew_list_pin:is_pinned/0.

prop_new_matches_list() ->
    ?FORALL(_, return(ok), skew_list_laws:new_matches_list_ensures()).

prop_new_preserves_valid() ->
    ?FORALL(_, return(ok), skew_list_laws:new_preserves_valid_ensures()).
