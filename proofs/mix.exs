defmodule SkewListProofs.MixProject do
  use Mix.Project

  # Verification only. This project never compiles ../src: verify.exs
  # proves the .beam that rebar3 builds.
  def project do
    [
      app: :skew_list_proofs,
      version: "0.0.0",
      elixir: "~> 1.18",
      erlc_paths: ["src"],
      deps: [
        # A git ref pins the exact commit; the Hex package also lacks
        # examples/otp, which these proofs use as templates.
        {:lynx,
         git: "https://github.com/josevalim/lynx", ref: "0126a980b13b80d962b20f07713b8c263e475017"}
      ]
    ]
  end
end
