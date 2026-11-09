{
  description = "Rocq with Trocq";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

    trocq-src = {
      url = "github:rocq-community/trocq";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, trocq-src }:
    let
      system = "aarch64-darwin";
      pkgs = nixpkgs.legacyPackages.${system};

      # Keep Rocq and its plugins on the same version.
      rocqPackages = pkgs.rocqPackages_9_1;
      rocq = rocqPackages.rocq-core;
      ocaml = rocq.ocamlPackages;

      # Trocq's standard-library build supports Coq-Elpi 3.4.0.
      elpi = rocqPackages.rocq-elpi.override {
        version = "3.4.0";       # Rocq-Elpi plugin
        elpi-version = "3.7.1";  # Underlying Elpi library
      };

      trocq = rocqPackages.mkRocqDerivation {
        pname = "trocq-std";
        version = "dev";
        src = trocq-src;

        propagatedBuildInputs = [ elpi ];

        buildFlags = [ "std" ];
        installTargets = [ "install-std" ];

        doCheck = true;
        checkTarget = "test-std";
      };
    in {
      packages.${system}.trocq = trocq;

      devShells.${system}.default = pkgs.mkShellNoCC {
        name = "rocq";

        packages = [
          pkgs.dune
          rocq
          elpi
          trocq

          ocaml.ocaml
          ocaml.utop
          ocaml.odoc
          ocaml.merlin
          ocaml.findlib
        ];
      };
    };
}
