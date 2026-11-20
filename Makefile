ifndef TROCQ_BUILD_ROCQPATH
$(error Enter the pinned toolchain with nix develop at the HoTTM root)
endif

export TROCQ_PREFIX := $(CURDIR)/.trocq-dev
export ROCQPATH := $(TROCQ_PREFIX):$(TROCQ_BUILD_ROCQPATH)
unexport COQPATH

.PHONY: integration foundations trocq check all
integration: trocq
	dune build --build-dir _build-local Infra/Trocq/Bridge.vo Foundation/Logic.vo

all: trocq
	dune build --build-dir _build-local

foundations:
	ROCQPATH="$(TROCQ_BUILD_ROCQPATH)" dune build --build-dir _build-local Foundation/Core/Equivalence.vo

trocq: foundations
	$(MAKE) -C vendor/trocq install-std COQLIBINSTALL="$(TROCQ_PREFIX)"

check: trocq
	$(MAKE) -C vendor/trocq test-std
	python3 Infra/Trocq/check-funext.py
	python3 Infra/Trocq/check-univalence.py
	python3 Infra/Trocq/check-inductives.py
