#!/usr/bin/env python3
"""
Deterministic crosscheck for polya-starshaped-conformal-exterior.

Checks:
1. Core exact-rational identities for minorants, unitarity ceiling, Santalo inequality,
   and multiply-connected Neumann bracketing.
2. C99 zero-libm interval certifier build-and-parity log (libc.so.6 only, FMA=0,
   -O0 == -O2, matching archived output SHA-256) and C++ radial-ODE duality verifier
   parity log (FMA=0, -O0 == -O2, matching archived output SHA-256).
3. Standalone Lean 4 axiom audit (45/45 audited declarations, standard kernel axioms
   only, zero sorry, zero native_decide) and independent leanchecker exit-0 record.
4. SHA-256 digest verification of every file listed in results/SHA256SUMS.txt.
"""

import hashlib
import re
import sys
from fractions import Fraction
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_exact_rationals() -> None:
    # P_2^+
    mu_p2 = Fraction(9, 25) - Fraction(1, 16)
    assert mu_p2 == Fraction(119, 400)
    assert 4 * mu_p2 - 1 == Fraction(19, 100)
    # P_3^{+,rat}
    mu_p3 = Fraction(17, 50)
    assert 4 * mu_p3 - 1 == Fraction(9, 25)
    # Vaaler P_2^V, P_3^V, P_4^V
    for n, expected in [(2, Fraction(1, 3)), (3, Fraction(1, 2)), (4, Fraction(3, 5))]:
        mu = Fraction(n, 2 * (n + 1))
        assert 4 * mu - 1 == expected
    # Hard Degree-2 Unitarity Ceiling and Santalo bounce-count threshold
    c2 = Fraction(1, 3)
    c1 = Fraction(1, 4)
    assert Fraction(3 * Fraction(7, 9) - 1, 2) * c2 + Fraction(1 - Fraction(7, 9), 2) * c1 == Fraction(1, 4)
    assert Fraction(7, 9) < Fraction(791, 986) < Fraction(319, 384)
    # P_2^{fl,rat} Santalo sharpened threshold
    mu_fl = Fraction(41, 125)
    r2_fl = Fraction(13, 125)
    m_fl = Fraction(18, 625)
    rho_star = (Fraction(1, 4) + (r2_fl + m_fl) / 2) / (mu_fl + (r2_fl + m_fl) / 2)
    assert rho_star == Fraction(791, 986)
    print(
        "[1/4] Exact rational core identities: PASS "
        "(P2+=19/100, P2V=1/3, P3+=9/25, P3V=1/2, P4V=3/5, walls 7/9 < 791/986 < 319/384)"
    )


def check_c99_log(pdir: Path) -> None:
    log_path = pdir / "code" / "c99_build_check.log"
    cert_path = pdir / "results" / "certify_conformal_geodesics_c99.txt"
    rad_path = pdir / "results" / "verify_conformal_radial_duality.txt"
    txt = log_path.read_text(encoding="utf-8")
    assert "NEEDED(-O0)=libc.so.6" in txt, "Missing NEEDED(-O0)=libc.so.6"
    assert "NEEDED(-O2)=libc.so.6" in txt, "Missing NEEDED(-O2)=libc.so.6"
    assert "FMA=0" in txt, "Missing FMA=0"
    assert "-O0 == -O2" in txt, "Missing -O0 == -O2"

    mc0 = re.search(r"CERT_SHA256\(-O0\)=([0-9a-f]{64})", txt)
    mc2 = re.search(r"CERT_SHA256\(-O2\)=([0-9a-f]{64})", txt)
    assert mc0 and mc2 and mc0.group(1) == mc2.group(1), "Certifier SHA-256 parity mismatch"
    cert_actual = sha256_file(cert_path)
    assert cert_actual == mc2.group(1), f"Archived certifier hash {cert_actual} != log {mc2.group(1)}"

    mr0 = re.search(r"RAD_SHA256\(-O0\)=([0-9a-f]{64})", txt)
    mr2 = re.search(r"RAD_SHA256\(-O2\)=([0-9a-f]{64})", txt)
    assert mr0 and mr2 and mr0.group(1) == mr2.group(1), "Radial verifier SHA-256 parity mismatch"
    rad_actual = sha256_file(rad_path)
    assert rad_actual == mr2.group(1), f"Archived radial hash {rad_actual} != log {mr2.group(1)}"

    print(
        f"[2/4] C99 & C++ build/parity log: PASS "
        f"(zero-libm certifier libc.so.6 ONLY, FMA=0, -O0 == -O2, "
        f"cert={cert_actual[:12]}..., rad={rad_actual[:12]}...)"
    )


def check_lean_records(pdir: Path) -> None:
    ax_path = pdir / "lean" / "axioms_check.txt"
    lc_path = pdir / "lean" / "leanchecker.txt"
    ax_txt = ax_path.read_text(encoding="utf-8")
    lc_txt = lc_path.read_text(encoding="utf-8")
    assert "sorryAx" not in ax_txt, "sorryAx found in axioms_check.txt"
    assert "ofReduceBool" not in ax_txt, "native_decide found in axioms_check.txt"
    # Normalize multi-line axiom listings wrapped by Lean
    joined = re.sub(r",\n\s+", ", ", ax_txt)
    decls = []
    for ln in joined.splitlines():
        s = ln.strip()
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$", s)
        m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", s)
        if m_dep:
            name = m_dep.group(1)
            axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            assert not bad, f"{name} uses disallowed axioms: {bad}"
            decls.append(name)
        elif m_none:
            decls.append(m_none.group(1))
    assert len(decls) == 45, f"Expected 45 audited Lean declarations, found {len(decls)}"
    assert "LEANCHECKER_EXIT=0" in lc_txt or "exit 0" in lc_txt.lower(), "leanchecker.txt missing exit 0"
    print(
        f"[3/4] Lean 4 axiom & leanchecker audit: PASS "
        f"({len(decls)}/45 declarations, standard axioms only, leanchecker exit 0)"
    )


def check_sha256sums(pdir: Path) -> None:
    sums_path = pdir / "results" / "SHA256SUMS.txt"
    lines = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert lines, "SHA256SUMS.txt is empty"
    checked = 0
    for ln in lines:
        parts = ln.split(None, 1)
        assert len(parts) == 2, f"Malformed SHA256SUMS line: {ln}"
        expected, rel = parts[0], parts[1].lstrip("*")
        fpath = pdir / rel
        assert fpath.is_file(), f"Missing file in SHA256SUMS.txt: {rel}"
        actual = sha256_file(fpath)
        assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
        checked += 1
    print(f"[4/4] SHA256SUMS.txt digest verification: PASS ({checked}/{checked} files verified)")


def main() -> None:
    pdir = Path(__file__).resolve().parent.parent
    check_exact_rationals()
    check_c99_log(pdir)
    check_lean_records(pdir)
    check_sha256sums(pdir)
    print("ALL CROSSCHECK VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
