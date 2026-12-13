OUT ?= $(HOME)/Library/Caches/near-n/bootstrap
PREFIX ?= $(HOME)/.local
REPO ?= near-research-org/N
export VERSION

.PHONY: check install

# The linker passes a table of three branch instructions in X2. Everything
# from the first stack frame through the return instruction comes from N.
define link
printf '.text\nLio:\n b _read\n b _write\n b _mmap\n.globl _main\n_main:\n adr x2, Lio\n .incbin "%s"\n' "$(OUT)/$(1)/body.bin" | \
  xcrun clang -arch arm64 -mmacosx-version-min=13.0 -x assembler -o "$(OUT)/$(1)/emit" -
endef

# SEED can be an earlier release. Only the first generation needs a seed.
check:
	mkdir -p "$(OUT)/0" "$(OUT)/1" "$(OUT)/2"
	cat ARM64.n macOS.n Emit.n > "$(OUT)/source.n"
ifeq ($(SEED),)
	bend Emit.bend -o "$(OUT)/bend-emit"
	"$(OUT)/bend-emit" "$(OUT)/source.n" Emit "$(OUT)/0/body.bin"
else
	"$(SEED)" Emit < "$(OUT)/source.n" > "$(OUT)/0/body.bin"
endif
	$(call link,0)
	"$(OUT)/0/emit" Emit < "$(OUT)/source.n" > "$(OUT)/1/body.bin"
	cmp "$(OUT)/0/body.bin" "$(OUT)/1/body.bin"
	$(call link,1)
	"$(OUT)/1/emit" Emit < "$(OUT)/source.n" > "$(OUT)/2/body.bin"
	cmp "$(OUT)/1/body.bin" "$(OUT)/2/body.bin"
	$(call link,2)
	cmp "$(OUT)/1/emit" "$(OUT)/2/emit"
	printf '\300\003\137\326' > "$(OUT)/ret.bin"
	"$(OUT)/2/emit" RET < ARM64.n > "$(OUT)/instruction.bin"
	cmp "$(OUT)/ret.bin" "$(OUT)/instruction.bin"
	(cat ARM64.n; printf 'word ∘ † RET MOV\n') | "$(OUT)/2/emit" word > "$(OUT)/pair.bin"
	printf '\340\003\001\252\051\240\374\077' | cmp - "$(OUT)/pair.bin"
	! printf 'bad ∘ ⊤\n' | "$(OUT)/2/emit" bad > "$(OUT)/invalid.bin"
	test ! -s "$(OUT)/invalid.bin"
	codesign --verify "$(OUT)/2/emit"
	install -m 755 "$(OUT)/2/emit" "$(OUT)/emit"

# Each release lives in its own directory. Only the active symlink moves.
install:
	@set -eu; \
	tag="$$VERSION"; \
	if [ -z "$$tag" ]; then \
	  tag=$$(gh release list -R "$(REPO)" --exclude-drafts --exclude-pre-releases --json tagName \
	    --jq '[.[].tagName | select(startswith("n-v"))][0] // empty'); \
	fi; \
	printf '%s\n' "$$tag" | grep -Eq '^n-v[0-9]+\.[0-9]+\.[0-9]+$$' || { echo 'Expected a release such as n-v0.1.0' >&2; exit 1; }; \
	root="$(PREFIX)/share/near-n"; active="$(PREFIX)/bin/emit"; \
	if [ -e "$$active" ] || [ -L "$$active" ]; then \
	  case "$$(readlink "$$active" || true)" in "$$root"/n-v*/emit-macos-arm64) ;; *) echo "Refusing to replace $$active" >&2; exit 1 ;; esac; \
	fi; \
	mkdir -p "$$root" "$(PREFIX)/bin"; \
	if [ ! -d "$$root/$$tag" ]; then \
	  tmp=$$(mktemp -d "$$root/.install.XXXXXXXX"); \
	  trap 'rm -f "$$tmp/emit-macos-arm64" "$$tmp/SHA256SUMS"; rmdir "$$tmp"' EXIT; \
	  gh release download "$$tag" -R "$(REPO)" -D "$$tmp" -p emit-macos-arm64 -p SHA256SUMS; \
	  (cd "$$tmp" && shasum -a 256 emit-macos-arm64 | cmp - SHA256SUMS && codesign --verify emit-macos-arm64); \
	  chmod 755 "$$tmp/emit-macos-arm64"; \
	  mv "$$tmp" "$$root/$$tag"; trap - EXIT; \
	fi; \
	(cd "$$root/$$tag" && shasum -a 256 emit-macos-arm64 | cmp - SHA256SUMS); \
	ln -sfn "$$root/$$tag/emit-macos-arm64" "$$active"; \
	echo "Installed $$tag at $$active"
