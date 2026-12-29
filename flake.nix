{
  description = "HoTTM mathematical development environment";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { nixpkgs, ... }:
    let
      inherit (nixpkgs) lib;
      shellsFor = system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          rocqPackages = pkgs.rocqPackages_9_1;
          rocq = rocqPackages.rocq-core;
          ocaml = rocq.ocamlPackages;
          elpi = rocqPackages.rocq-elpi.override {
            version = "3.4.0";
            elpi-version = "3.7.1";
          };
          elpi351 = elpi.overrideAttrs (_: {
            name = "rocq9.1-elpi-3.5.1";
            version = "3.5.1";
            src = pkgs.fetchurl {
              url = "https://codeload.github.com/LPCIC/coq-elpi/tar.gz/refs/tags/v3.5.1";
              hash = "sha256-jY4ykX29FBZZ5/0cIZJI6cP0470hnmKCO1RAG9ZcVrs=";
              name = "coq-elpi-3.5.1.tar.gz";
            };
          });
          shell = plugin: extras:
            let
              tools = with pkgs; [ rocq ] ++ lib.optional (plugin != null) plugin ++ [
                ocaml.ocaml ocaml.findlib dune
                stdenv.cc stdenv.cc.bintools
                gnumake bash coreutils diffutils findutils gawk gnugrep gnused rsync
                (python3.withPackages (ps: [ ps.filelock ]))
              ] ++ lib.optionals stdenv.hostPlatform.isDarwin [ apple-sdk ];
            in pkgs.mkShell {
              name = "hottm";
              packages = tools ++ [ pkgs.gitMinimal ] ++ extras;
              # Store paths identify all transitive inputs, including native ABI and SDK.
              HOTTM_TOOLCHAIN_ID = builtins.hashString "sha256" (lib.concatMapStringsSep "\n" toString tools);
              ROCQLIB = "${rocq}/lib/coq";
              ROCQRUNTIMELIB = "${rocq}/lib/rocq-runtime";
              OCAMLLIB = "${ocaml.ocaml}/lib/ocaml";
              OCAMLFIND_CONF = "${ocaml.findlib}/etc/findlib.conf";
              DUNE_CACHE = "disabled";
              TROCQ_ROCQ_ELPI_VERSION = if plugin == null then "" else plugin.version;
              TROCQ_BUILD_ROCQPATH = if plugin == null then "" else "${plugin}/lib/coq/${rocq.rocq-version}/user-contrib";
              shellHook = ''
                export TROCQ_BUILD_OCAMLPATH="$OCAMLPATH"
                export ROCQPATH="$TROCQ_BUILD_ROCQPATH"
                export COQPATH=
                root=$(pwd -P)
                while [ "$root" != / ] && [ ! -f "$root/tools/native-transfer.py" ]; do
                  root=$(dirname "$root")
                done
                if [ "$root" != / ]; then
                  build_root=$(python3 "$root/tools/live-build.py" --print-build-root) || exit 1
                  export DUNE_BUILD_DIR="$build_root/_build-local"
                  export TROCQ_PREFIX="$build_root/.trocq-dev"
                  export OCAMLPATH="$DUNE_BUILD_DIR/install/default/lib''${OCAMLPATH:+:$OCAMLPATH}"
                  export ROCQPATH=""
                else
                  unset TROCQ_PREFIX
                fi
                unset root build_root
                # Editors can retain this environment after nix develop removes its scratch directory.
                for temp_var in TMPDIR TMP TEMP TEMPDIR; do
                  if [[ -n "''${NIX_BUILD_TOP:-}" && "''${!temp_var:-}" = "$NIX_BUILD_TOP" ]]; then
                    export "$temp_var=$(dirname -- "$NIX_BUILD_TOP")"
                  fi
                done
                unset temp_var
              '';
            };
        in lib.optionalAttrs
          (ocaml.ocaml.nativeCompilers &&
            lib.all (lib.meta.availableOn pkgs.stdenv.hostPlatform) [ ocaml.findlib rocq ]) ({
          native = shell null [];
          default = shell null [];
          interactive = shell null [ ocaml.utop ocaml.odoc ocaml.merlin ];
        } // lib.optionalAttrs (lib.meta.availableOn pkgs.stdenv.hostPlatform elpi) {
          comparison = shell elpi [];
          elpi351 = shell elpi351 [];
        });
    in {
      devShells = lib.genAttrs lib.systems.flakeExposed shellsFor;
    };
}
