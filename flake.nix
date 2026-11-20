{
  description = "Rocq with Trocq";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { nixpkgs, ... }:
    let
      system = "aarch64-darwin";
      pkgs = nixpkgs.legacyPackages.${system};

      # Keep Rocq and its plugins on the same version.
      rocqPackages = pkgs.rocqPackages_9_1;
      rocq = rocqPackages.rocq-core;
      ocaml = rocq.ocamlPackages;

      # Keep Trocq on the Elpi version supported by the pinned source.
      elpi = rocqPackages.rocq-elpi.override {
        version = "3.4.0";       # Rocq-Elpi plugin
        elpi-version = "3.7.1";  # Underlying Elpi library
      };

      # Comparison shell only. Keep the same Rocq, OCaml and underlying Elpi.
      elpi351 = elpi.overrideAttrs (_: {
        name = "rocq9.1-elpi-3.5.1";
        version = "3.5.1";
        src = pkgs.fetchurl {
          url = "https://codeload.github.com/LPCIC/coq-elpi/tar.gz/refs/tags/v3.5.1";
          hash = "sha256-jY4ykX29FBZZ5/0cIZJI6cP0470hnmKCO1RAG9ZcVrs=";
          name = "coq-elpi-3.5.1.tar.gz";
        };
      });

      shell = plugin: pkgs.mkShellNoCC {
        name = "rocq";

        shellHook = ''
          export TROCQ_PREFIX="$PWD/.trocq-dev"
          export TROCQ_ROCQ_ELPI_VERSION="${plugin.version}"
          export TROCQ_BUILD_ROCQPATH="${plugin}/lib/coq/9.1/user-contrib"
          export ROCQPATH="$TROCQ_PREFIX:$TROCQ_BUILD_ROCQPATH"
          unset COQPATH
        '';

        packages = [
          pkgs.dune
          rocq
          plugin
          pkgs.gnumake
          pkgs.coreutils
          pkgs.python3

          pkgs.codex

          ocaml.ocaml
          ocaml.utop
          ocaml.odoc
          ocaml.merlin
          ocaml.findlib
        ];
      };
    in {
      devShells.${system} = {
        default = shell elpi;
        elpi351 = shell elpi351;
      };
    };
}
