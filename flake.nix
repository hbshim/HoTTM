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

    in {
      devShells.${system}.default = pkgs.mkShellNoCC {
        name = "rocq";

        shellHook = ''
          export TROCQ_PREFIX="$PWD/.trocq-dev"
          export TROCQ_BUILD_ROCQPATH="${elpi}/lib/coq/9.1/user-contrib"
          export ROCQPATH="$TROCQ_PREFIX:$TROCQ_BUILD_ROCQPATH"
          unset COQPATH
        '';

        packages = [
          pkgs.dune
          rocq
          elpi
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
    };
}
