ifdef TROCQ_BUILD_ROCQPATH
export ROCQPATH := $(TROCQ_BUILD_ROCQPATH)
endif

all: std
.PHONY: all

std:
	rm -f _CoqProject
	ln -s std/_CoqProject _CoqProject
	$(MAKE) -C std all
.PHONY: std

install-std: std
	$(MAKE) -C std install
.PHONY: install-std


test-std: std
	rm -f tests/_CoqProject
	ln -s _CoqProject.std tests/_CoqProject
	$(MAKE) COQPROJECTFILE=./_CoqProject.std -C tests all
.PHONY: test-std

clean:
	$(MAKE) -C std clean
	$(MAKE) COQPROJECTFILE=./_CoqProject.std  -C tests clean
.PHONY: clean
