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
          shell = extras:
            let
              tools = with pkgs; [
                rocq
                ocaml.ocaml ocaml.findlib dune
                stdenv.cc stdenv.cc.bintools
                gnumake bash coreutils diffutils findutils gawk gnugrep gnused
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
              shellHook = ''
                export TROCQ_BUILD_OCAMLPATH="$OCAMLPATH"
                export ROCQPATH=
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
            lib.all (lib.meta.availableOn pkgs.stdenv.hostPlatform) [ ocaml.findlib rocq ]) {
          native = shell [];
          default = shell [];
          interactive = shell [ ocaml.utop ocaml.odoc ocaml.merlin ];
        };
    in {
      devShells = lib.genAttrs lib.systems.flakeExposed shellsFor;
    };
}
