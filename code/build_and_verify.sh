#!/usr/bin/env bash
set -euo pipefail

# Build and verify all code artifacts for polya-starshaped-conformal-exterior.
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PAPER_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
CODE_DIR="${PAPER_DIR}/code"
RESULTS_DIR="${PAPER_DIR}/results"
mkdir -p "${RESULTS_DIR}"

WORK_DIR="${PAPER_DIR}/.build_verify_work"
rm -rf "${WORK_DIR}"
mkdir -p "${WORK_DIR}"
trap 'rm -rf "${WORK_DIR}"' EXIT

# ---------------------------------------------------------------------------
# 1. Standalone zero-libm, zero-FMA outward-rounded C99 interval certifier
# ---------------------------------------------------------------------------
CERT_SRC="${CODE_DIR}/certify_conformal_geodesics_c99.c"
CERT_O0="${WORK_DIR}/certify_conformal_geodesics_O0"
CERT_O2="${WORK_DIR}/certify_conformal_geodesics_O2"
CERT_OUT_O0="${WORK_DIR}/cert_out_O0.txt"
CERT_OUT_O2="${WORK_DIR}/cert_out_O2.txt"

CERT_CFLAGS=(-std=c99 -Wall -Wextra -Werror -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin)

echo "=== 1. Compiling zero-libm C99 interval certifier at -O0 and -O2 ==="
gcc "${CERT_CFLAGS[@]}" -O0 "${CERT_SRC}" -o "${CERT_O0}"
gcc "${CERT_CFLAGS[@]}" -O2 "${CERT_SRC}" -o "${CERT_O2}"

NEEDED_O0="$(readelf -d "${CERT_O0}" | awk '/\(NEEDED\)/ {print $NF}' | tr -d '[]' | sort | tr '\n' ' ' | sed 's/ *$//')"
NEEDED_O2="$(readelf -d "${CERT_O2}" | awk '/\(NEEDED\)/ {print $NF}' | tr -d '[]' | sort | tr '\n' ' ' | sed 's/ *$//')"
if [[ "${NEEDED_O0}" != "libc.so.6" || "${NEEDED_O2}" != "libc.so.6" ]]; then
  echo "FAIL: certifier linked unexpected libraries (O0='${NEEDED_O0}', O2='${NEEDED_O2}')" >&2
  exit 1
fi

CERT_FMA_O0="$(objdump -d "${CERT_O0}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
CERT_FMA_O2="$(objdump -d "${CERT_O2}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
if [[ "${CERT_FMA_O0}" -ne 0 || "${CERT_FMA_O2}" -ne 0 ]]; then
  echo "FAIL: FMA instructions in certifier (O0=${CERT_FMA_O0}, O2=${CERT_FMA_O2})" >&2
  exit 1
fi

"${CERT_O0}" > "${CERT_OUT_O0}"
"${CERT_O2}" > "${CERT_OUT_O2}"

CERT_SHA_O0="$(sha256sum "${CERT_OUT_O0}" | awk '{print $1}')"
CERT_SHA_O2="$(sha256sum "${CERT_OUT_O2}" | awk '{print $1}')"
if [[ "${CERT_SHA_O0}" != "${CERT_SHA_O2}" ]]; then
  echo "FAIL: certifier -O0 and -O2 output mismatch (${CERT_SHA_O0} vs ${CERT_SHA_O2})" >&2
  diff -u "${CERT_OUT_O0}" "${CERT_OUT_O2}" || true
  exit 1
fi

cp "${CERT_OUT_O2}" "${RESULTS_DIR}/certify_conformal_geodesics_c99.txt"

# ---------------------------------------------------------------------------
# 2. Non-tautological radial-ODE conformal relative duality verifier (C++)
# ---------------------------------------------------------------------------
RAD_SRC="${CODE_DIR}/verify_conformal_radial_duality.cpp"
RAD_O0="${WORK_DIR}/verify_conformal_radial_duality_O0"
RAD_O2="${WORK_DIR}/verify_conformal_radial_duality_O2"
RAD_OUT_O0="${WORK_DIR}/rad_out_O0.txt"
RAD_OUT_O2="${WORK_DIR}/rad_out_O2.txt"

RAD_CXXFLAGS=(-std=c++17 -Wall -Wextra -Werror -ffp-contract=off -mno-fma)

echo "=== 2. Compiling C++ radial-ODE conformal relative duality verifier at -O0 and -O2 ==="
g++ "${RAD_CXXFLAGS[@]}" -O0 "${RAD_SRC}" -o "${RAD_O0}"
g++ "${RAD_CXXFLAGS[@]}" -O2 "${RAD_SRC}" -o "${RAD_O2}"

RAD_FMA_O0="$(objdump -d "${RAD_O0}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
RAD_FMA_O2="$(objdump -d "${RAD_O2}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
if [[ "${RAD_FMA_O0}" -ne 0 || "${RAD_FMA_O2}" -ne 0 ]]; then
  echo "FAIL: FMA instructions in radial verifier (O0=${RAD_FMA_O0}, O2=${RAD_FMA_O2})" >&2
  exit 1
fi

"${RAD_O0}" > "${RAD_OUT_O0}"
"${RAD_O2}" > "${RAD_OUT_O2}"

RAD_SHA_O0="$(sha256sum "${RAD_OUT_O0}" | awk '{print $1}')"
RAD_SHA_O2="$(sha256sum "${RAD_OUT_O2}" | awk '{print $1}')"
if [[ "${RAD_SHA_O0}" != "${RAD_SHA_O2}" ]]; then
  echo "FAIL: radial verifier -O0 and -O2 output mismatch (${RAD_SHA_O0} vs ${RAD_SHA_O2})" >&2
  diff -u "${RAD_OUT_O0}" "${RAD_OUT_O2}" || true
  exit 1
fi

cp "${RAD_OUT_O2}" "${RESULTS_DIR}/verify_conformal_radial_duality.txt"

# ---------------------------------------------------------------------------
# 3. Exact rational zero-float Python verifier
# ---------------------------------------------------------------------------
echo "=== 3. Running exact rational zero-float Python verifier ==="
python3 -I "${CODE_DIR}/verify_conformal_constants_exact.py" > "${RESULTS_DIR}/verify_conformal_constants_exact.txt"

# ---------------------------------------------------------------------------
# 4. Write build-and-parity logs
# ---------------------------------------------------------------------------
cat > "${CODE_DIR}/c99_build_check.log" <<EOF
C99 zero-libm interval certifier and C++ radial-ODE duality build and parity check

[Certifier]
Source: code/certify_conformal_geodesics_c99.c
Role: standalone outward-rounded IEEE-754 interval certifier (proof-supporting certificate; zero libm)
Flags: -std=c99 -Wall -Wextra -Werror -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin
NEEDED(-O0)=${NEEDED_O0}
NEEDED(-O2)=${NEEDED_O2}
FMA=0 (objdump -d O0=${CERT_FMA_O0}, O2=${CERT_FMA_O2})
CERT_SHA256(-O0)=${CERT_SHA_O0}
CERT_SHA256(-O2)=${CERT_SHA_O2}
Parity: -O0 == -O2 (byte-identical)

[RadialDualityCorroborator]
Source: code/verify_conformal_radial_duality.cpp
Role: non-tautological radial-ODE relative inside-outside duality corroboration (evidence only)
Flags: -std=c++17 -Wall -Wextra -Werror -ffp-contract=off -mno-fma
FMA=0 (objdump -d O0=${RAD_FMA_O0}, O2=${RAD_FMA_O2})
RAD_SHA256(-O0)=${RAD_SHA_O0}
RAD_SHA256(-O2)=${RAD_SHA_O2}
Parity: -O0 == -O2 (byte-identical)
EOF

cp "${CODE_DIR}/c99_build_check.log" "${RESULTS_DIR}/build_and_parity.log"

echo "ALL BUILD AND PARITY CHECKS PASSED."
