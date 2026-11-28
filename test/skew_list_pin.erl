-module(skew_list_pin).
-moduledoc "Detects whether tests run on the OTP release pinned in .tool-versions.".
-export([is_pinned/0, pinned_otp/0, running_otp/0]).

-spec is_pinned() -> boolean().
is_pinned() -> pinned_otp() =:= running_otp().

-spec pinned_otp() -> string().
pinned_otp() ->
    {ok, Bin} = file:read_file(filename:join(root(), ".tool-versions")),
    Lines = string:split(string:trim(binary_to_list(Bin)), "\n", all),
    [Version] = [V || Line <- Lines, ["erlang", V] <- [string:lexemes(Line, " ")]],
    Version.

-spec running_otp() -> string().
running_otp() ->
    Rel = erlang:system_info(otp_release),
    {ok, Bin} = file:read_file(filename:join([code:root_dir(), "releases", Rel, "OTP_VERSION"])),
    string:trim(binary_to_list(Bin)).

%% rebar3 runs tests from the project root.
root() ->
    {ok, Cwd} = file:get_cwd(),
    Cwd.
