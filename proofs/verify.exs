# Verifies the skew_list laws. The only proof entry point; see proofs/README.md.
#
#   mix run verify.exs                    # must run on the pinned toolchain
#   mix run verify.exs --allow-unpinned   # non-authoritative run on another OTP

defmodule Verify do
  import Lynx.Lean, only: [sigil_LEAN: 2]

  @root Path.expand("..", __DIR__)
  @here __DIR__

  # Laws each export needs: matches, raises_like when it can raise, and
  # preserves_valid when it returns a skew list. proofs/LAWS.md mirrors this map.
  @catalogue %{
    {:new, 0} => [:matches, :preserves_valid],
    {:cons, 2} => [:matches, :preserves_valid],
    {:hd, 1} => [:matches, :raises_like],
    {:tl, 1} => [:matches, :raises_like, :preserves_valid],
    {:length, 1} => [:matches],
    {:nth, 2} => [:matches, :raises_like],
    {:update, 3} => [:matches, :raises_like, :preserves_valid],
    {:nthtail, 2} => [:matches, :raises_like, :preserves_valid],
    {:to_list, 1} => [:matches],
    {:from_list, 1} => [:matches, :raises_like, :preserves_valid],
    {:reverse, 1} => [:matches, :preserves_valid],
    {:append, 2} => [:matches, :preserves_valid],
    {:foldl, 3} => [:matches, :raises_like],
    {:foldr, 3} => [:matches, :raises_like],
    {:map, 2} => [:matches, :raises_like, :preserves_valid],
    {:filter, 2} => [:matches, :raises_like, :preserves_valid],
    {:last, 1} => [:matches, :raises_like],
    {:member, 2} => [:matches],
    {:all, 2} => [:matches, :raises_like],
    {:any, 2} => [:matches, :raises_like],
    {:sublist, 2} => [:matches, :raises_like, :preserves_valid],
    {:sublist, 3} => [:matches, :raises_like, :preserves_valid],
    {:split, 2} => [:matches, :raises_like, :preserves_valid],
    {:duplicate, 2} => [:matches, :raises_like, :preserves_valid],
    {:zip, 2} => [:matches, :raises_like, :preserves_valid],
    {:unzip, 1} => [:matches, :raises_like, :preserves_valid],
    {:mapfoldl, 3} => [:matches, :raises_like, :preserves_valid],
    {:mapfoldr, 3} => [:matches, :raises_like, :preserves_valid]
  }

  # Layer 1 files, in load order, then the Layer 2 prelude.
  @layer1 ~w(Tree Errors SkewList Oracles Ops Correct Sizes Valid Index Drop AppendReverse HigherOrder Tier3 Tier4 Build)
  @postludes ~w(LawHelpers OracleLinks BuildLinks Refinement Equality HigherOrderLinks Tier3Links Tier4Links)

  def main(args) do
    unpinned? = "--allow-unpinned" in args
    ci? = System.get_env("CI") == "true"
    pins = pins()

    pin_check(pins, unpinned?)
    beam = build()
    compiler_check(beam)
    coverage_check()

    reports =
      Lynx.Laws.verify([:skew_list_laws],
        preludes: preludes(),
        postludes:
          Enum.map(
            @postludes,
            &Lynx.Lean.from_file!(Path.join([@here, "lynx_lean", &1 <> ".lean"]))
          ),
        # Integer recursion Lean cannot see terminate: the proofs establish
        # that each call in the laws' domain returns.
        termination_suffixes: %{
          {:skew_list, :top_size, 2} => ~LEAN"partial_fixpoint",
          {:skew_list, :spine_sizes, 3} => ~LEAN"partial_fixpoint",
          {:skew_list, :fill_tree, 2} => ~LEAN"partial_fixpoint",
          {:skew_list, :fill_tree_rev, 2} => ~LEAN"partial_fixpoint",
          {:skew_list, :dup_tree, 2} => ~LEAN"partial_fixpoint",
          {:lists, :duplicate, 3} => ~LEAN"partial_fixpoint"
        },
        cache: not ci?,
        debug_dir: Path.join(@here, "debug"),
        debug: if(System.get_env("LYNX_DEBUG_LEAN"), do: :lean, else: nil)
      )

    print(reports)
    write_report(reports, pins, beam, unpinned?)

    failed = Enum.reject(reports, &(&1.status == :ok))
    cached = if ci?, do: Enum.filter(reports, & &1.cached), else: []

    cond do
      failed != [] -> halt("verification failed: #{Enum.map_join(failed, ", ", & &1.module)}")
      cached != [] -> halt("cached reports in CI: #{Enum.map_join(cached, ", ", & &1.module)}")
      true -> IO.puts("verify: all laws verified")
    end
  end

  defp pins do
    tools =
      Path.join(@root, ".tool-versions")
      |> File.read!()
      |> String.split("\n", trim: true)
      |> Map.new(fn line ->
        [k, v] = String.split(line)
        {k, v}
      end)

    %{
      otp: tools["erlang"],
      elixir: tools["elixir"] |> String.split("-") |> hd(),
      rebar: tools["rebar"],
      lean: File.read!(Path.join(@here, "lean-toolchain")) |> String.trim(),
      lynx: lynx_sha()
    }
  end

  defp lynx_sha do
    {:ok, lock} = File.read(Path.join(@here, "mix.lock"))
    [_, sha] = Regex.run(~r/"lynx": \{:git, "[^"]+", "([0-9a-f]{40})"/, lock)
    sha
  end

  defp running_otp do
    rel = :erlang.system_info(:otp_release)
    Path.join([:code.root_dir(), "releases", rel, "OTP_VERSION"]) |> File.read!() |> String.trim()
  end

  defp pin_check(pins, unpinned?) do
    actual = %{otp: running_otp(), elixir: System.version()}

    mismatch =
      for k <- [:otp, :elixir], actual[k] != pins[k], do: "#{k} #{actual[k]} (pinned #{pins[k]})"

    cond do
      mismatch == [] -> :ok
      unpinned? -> IO.puts("verify: NON-AUTHORITATIVE run: " <> Enum.join(mismatch, ", "))
      true -> halt("toolchain differs from .tool-versions: " <> Enum.join(mismatch, ", "))
    end
  end

  # Build with rebar3 and verify that .beam; never compile skew_list.erl here.
  defp build do
    {out, status} = System.cmd("rebar3", ["compile"], cd: @root, stderr_to_stdout: true)
    if status != 0, do: halt("rebar3 compile failed:\n" <> out)
    ebin = Path.join(@root, "_build/default/lib/skew_list/ebin")
    true = Code.prepend_path(ebin)
    :code.purge(:skew_list)
    {:module, :skew_list} = :code.load_abs(String.to_charlist(Path.join(ebin, "skew_list")))
    Path.join(ebin, "skew_list.beam")
  end

  defp compiler_check(beam) do
    {:ok, {:skew_list, [compile_info: info]}} =
      :beam_lib.chunks(String.to_charlist(beam), [:compile_info])

    built = to_string(info[:version])
    running = to_string(Application.spec(:compiler, :vsn))
    if built != running, do: halt("skew_list.beam built by compiler #{built}, running #{running}")
  end

  defp coverage_check do
    exports = for {f, a} <- :skew_list.module_info(:exports), f != :module_info, do: {f, a}

    # A law covers an export when its name has the export's prefix and it
    # takes as many arguments as the export (sublist/2 and sublist/3 differ).
    laws =
      for {:law, entries} <- :skew_list_laws.module_info(:attributes),
          %{name: {name, args}} <- entries,
          do: {Atom.to_string(name), length(args)}

    problems =
      for {f, a} = export <- exports, reduce: [] do
        acc ->
          case Map.fetch(@catalogue, export) do
            :error ->
              ["#{f}/#{a} is exported but not in @catalogue" | acc]

            {:ok, kinds} ->
              missing =
                for kind <- kinds,
                    not Enum.any?(laws, fn {law, n} -> n == a and law_for?(law, f, kind) end),
                    do: kind

              if missing == [],
                do: acc,
                else: ["#{f}/#{a} lacks #{Enum.join(missing, ", ")} law(s)" | acc]
          end
      end

    if problems != [], do: halt("law coverage: " <> Enum.join(Enum.reverse(problems), "; "))
  end

  defp law_for?(law, f, :preserves_valid),
    do: law == "#{f}_preserves_valid" or String.starts_with?(law, "#{f}_preserves_valid_")

  defp law_for?(law, f, kind), do: String.starts_with?(law, "#{f}_#{kind}_")

  # One Lean module: a header, then every Layer 1 file and Encode.lean with
  # their own header lines blanked (so diagnostics keep their line numbers).
  defp preludes do
    header = ~s(module\n\npublic import Lynx\n\n@[expose] public section\n)

    files =
      Enum.map(@layer1, &Path.join([@here, "lean", "SkewModel", &1 <> ".lean"])) ++
        [Path.join([@here, "lynx_lean", "Encode.lean"])]

    first = %Lynx.Lean{
      source: header,
      file: Path.join(@here, "verify.exs"),
      span: {1, 1},
      indentation: 0
    }

    [first | Enum.map(files, &strip_header(Lynx.Lean.from_file!(&1)))]
  end

  defp strip_header(%Lynx.Lean{source: source} = lean) do
    blanked =
      source
      |> String.split("\n")
      |> Enum.map(fn line ->
        if Regex.match?(~r/^(module|(public )?import .*|@\[expose\] public section)\s*$/, line),
          do: "",
          else: line
      end)
      |> Enum.join("\n")

    %{lean | source: blanked}
  end

  defp print(reports) do
    for r <- reports do
      IO.puts("#{r.module} #{r.status} cached=#{r.cached} #{r.time_ms}ms")
      for t <- r.theorems, do: IO.puts("  theorem #{t.name} #{t.time_ms}ms")

      for d <- r.diagnostics,
          d.severity == :error,
          do: IO.puts("  #{d.file}:#{d[:line]}: #{d.message}")
    end
  end

  # The fun table Lynx built for the laws program, read from its debug output.
  # Every entry must be a sample fun; the higher-order laws range over these.
  defp fun_table do
    path = Path.join([@here, "debug", "Erlang", "program.lean"])

    if File.exists?(path) do
      ~r/Lynx\.Dispatcher\.find fun_table "([^"]+)" "([^"]+)" (\d+)/
      |> Regex.scan(File.read!(path), capture: :all_but_first)
      |> Enum.map(fn [m, f, a] -> "#{m}:#{f}/#{a}" end)
      |> Enum.uniq()
      |> Enum.sort()
    else
      []
    end
  end

  defp write_report(reports, pins, beam, unpinned?) do
    commit =
      case System.cmd("git", ["rev-parse", "HEAD"], cd: @root, stderr_to_stdout: true) do
        {sha, 0} -> sha
        _ -> "uncommitted"
      end

    report = %{
      commit: String.trim(commit),
      authoritative: not unpinned?,
      date: Date.utc_today() |> Date.to_iso8601(),
      pins: pins,
      running: %{
        otp: running_otp(),
        elixir: System.version(),
        compiler: to_string(Application.spec(:compiler, :vsn))
      },
      skew_list_beam_md5:
        beam
        |> String.to_charlist()
        |> :beam_lib.md5()
        |> elem(1)
        |> elem(1)
        |> Base.encode16(case: :lower),
      fun_table: fun_table(),
      modules: Enum.map(reports, &Map.take(&1, [:module, :status, :cached, :time_ms, :theorems]))
    }

    path = Path.join(@here, "_build/verification_report.json")
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, JSON.encode!(report))
  end

  defp halt(message) do
    IO.puts(:stderr, "verify: " <> message)
    System.halt(1)
  end
end

Verify.main(System.argv())
