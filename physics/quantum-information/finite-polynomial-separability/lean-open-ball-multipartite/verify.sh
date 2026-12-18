#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the pinned, prebuilt .lake/packages directory.}"
lean_bin="${LEAN_BIN:-lean}"
lean_bin="$(command -v "$lean_bin")"
version="$("$lean_bin" --version)"
case "$version" in
  *"version 4.24.0"*"797c613"*) ;;
  *) printf 'Unexpected Lean compiler: %s\n' "$version" >&2; exit 1;;
esac
check_sources() {
  while read -r want p; do
    test "$(git hash-object -- "$p")" = "$want" || {
      printf 'Source/lock mismatch: %s\n' "$p" >&2; exit 1;
    }
  done <<'PINS'
8bcc07be410f23019e0c3813523ce868bceeb1b1 ../lean-multipartite/lake-manifest.json
c00a53503cc3cc776c290056ed21ce7e5d80b083 ../lean-multipartite/lean-toolchain
4c6e0648943260ef5e69dfec46b8641fe136d8b6 ../lean-multipartite/ThreeQubitStrictPPT24.lean
2c76799e74a894e478bb31f0f0e7f11d5ac80b2f ../lean-multipartite/MultipartiteDensity24.lean
a7a9ce1e6699cb5f22daf8df1b10a4574489a769 ../lean-multipartite/ThreeQubitAllCut24.lean
ad80f664a29100cfee3695808d3a7ab6b18a1b0f ../lean-multipartite/MultipartiteAllCut24.lean
4c4be9b30525104bbda179438c6d6f2b2943a22a OpenBallAllPre24.lean
a2efed177b6bb217c223c680ca2556893fa36d81 NearEmbeddedReference24.lean
5b324f1cf54df679c30b9dfd1f05c27cc416beba AnyPureProductTarget24.lean
0e2ac6072eb81bac02df3814820eb0a37d60b3c0 OpenBallMultipartite24.lean
PINS
}
check_deps() {
  BUILD_PATH=
  while read -r p rev; do
    local d="$LEAN_PACKAGES/$p"
    test "$(git -C "$d" rev-parse HEAD)" = "$rev"
    GIT_OPTIONAL_LOCKS=0 git -C "$d" diff --quiet HEAD --
    if test -d "$d/.lake/build/lib/lean"; then
      local path
      path="$(cd "$d/.lake/build/lib/lean" && pwd -P)"
      BUILD_PATH="${BUILD_PATH:+$BUILD_PATH:}$path"
    fi
  done <<'PINS'
mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7
plausible dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805
LeanSearchClient 99657ad92e23804e279f77ea6dbdeebaa1317b98
importGraph d768126816be17600904726ca7976b185786e6b9
proofwidgets 556caed0eadb7901e068131d1be208dd907d07a2
aesop 725ac8cd67acd70a7beaf47c3725e23484c1ef50
Qq dea6a3361fa36d5a13f87333dc506ada582e025c
batteries 8da40b72fece29b7d3fe3d768bac4c8910ce9bee
Cli 91c18fa62838ad0ab7384c03c9684d99d306e1da
PINS
  test -n "$BUILD_PATH"
}
check_sources
check_deps
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$BUILD_PATH"
base_modules=(ThreeQubitStrictPPT24 MultipartiteDensity24 ThreeQubitAllCut24 MultipartiteAllCut24)
local_modules=(OpenBallAllPre24 NearEmbeddedReference24 AnyPureProductTarget24 OpenBallMultipartite24)
for module in "${base_modules[@]}"; do
  cp -- "../lean-multipartite/$module.lean" "$out/"
done
for module in "${local_modules[@]}"; do
  cp -- "$module.lean" "$out/"
done
cp -- Verify.lean "$out/"
(
  cd "$out"
  for module in "${base_modules[@]}" "${local_modules[@]}"; do
    "$lean_bin" -o "$module.olean" "$module.lean"
  done
  "$lean_bin" Verify.lean | tee verify.log
)
grep -Fx "'ChenDokovic.qCD_OpenBall_multipartite24' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/verify.log"
if grep -Fq 'sorryAx' "$out/verify.log"; then
  exit 1
fi
check_sources
check_deps
