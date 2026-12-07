"""Adversarial pytest suite for Cycle #4: Exact Immanant-Hermite Wronskian Duality,
Weighted Calogero-Moser Convexity, and All-Weight Obstructions."""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import factorial
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_immanant_hermite_wronskian as V


@pytest.mark.parametrize("w", [1, 2, 3, 4, 5, 6, 7])
def test_exact_immanant_wronskian_duality(w: int) -> None:
    for mu in V.partitions(w):
        lhs = V.qpoly_scale(V.mu_Kw_direct_mn(mu), Fraction(V.hook_dim(mu), factorial(w)))
        mup = V.conjugate(mu)
        jt = V.jacobi_trudi_raw(mup)
        assert lhs == jt
        m = len(mup)
        K = tuple(mup[m - 1 - j] + j for j in range(m))
        wr = V.wronskian_He(K)
        denom = 1
        for k in K:
            denom *= factorial(k)
        assert lhs == V.qpoly_scale(wr, Fraction(1, denom))


@pytest.mark.parametrize(
    "mu",
    [
        (2, 1),
        (2, 2),
        (3, 1),
        (2, 2, 1, 1),
        (3, 2, 1),
        (3, 3, 1, 1),
        (4, 2, 1, 1),
        (3, 2, 2, 1, 1),
        (4, 3, 2, 1),
        (5, 3, 2, 1, 1),
    ],
)
def test_conjugation_duality_and_origin_mult(mu: tuple[int, ...]) -> None:
    w = sum(mu)
    r, _, _ = V.two_core_and_quotient(mu)
    c_r = r * (r + 1) // 2
    p = V.mu_Kw_fast(mu)
    assert all(p[i] == V.ZERO for i in range(c_r))
    assert p[c_r] != V.ZERO
    pc = V.mu_Kw_fast(V.conjugate(mu))
    for i in range(w + 1):
        expected = -p[i] if (((w - i) // 2) % 2 == 1) else p[i]
        assert pc[i] == expected


@pytest.mark.parametrize("w", [2, 3, 4, 5, 6, 7, 8, 9, 10])
def test_universal_reciprocal_root_sum_law(w: int) -> None:
    for mu in V.partitions(w):
        r, alpha, beta = V.two_core_and_quotient(mu)
        c_r = r * (r + 1) // 2
        v = (w - c_r) // 2
        if v >= 1:
            p = V.mu_Kw_fast(mu)
            e_vm1 = (V.NEG_ONE if ((v - 1) % 2 == 1) else V.ONE) * p[c_r + 2]
            e_v = (V.NEG_ONE if (v % 2 == 1) else V.ONE) * p[c_r]
            assert V.q_div(e_vm1, e_v) == Fraction(sum(alpha) - sum(beta), 2 * r + 1)


@pytest.mark.parametrize("w", [4, 6, 8, 10, 12])
def test_second_tail_ratio_r0_law(w: int) -> None:
    for mu in V.partitions(w):
        r, alpha, beta = V.two_core_and_quotient(mu)
        if r != 0:
            continue
        v = w // 2
        p = V.mu_Kw_fast(mu)
        e_vm2 = (V.NEG_ONE if ((v - 2) % 2 == 1) else V.ONE) * p[4]
        e_v = (V.NEG_ONE if (v % 2 == 1) else V.ONE) * p[0]
        a0, b0 = sum(alpha), sum(beta)
        c1a, _ = V.content_moments(alpha)
        c1b, _ = V.content_moments(beta)
        assert Fraction(6) * V.q_div(e_vm2, e_v) == Fraction(
            -((a0 - b0) * (a0 - b0)) + v - 4 * c1a + 4 * c1b
        )


@pytest.mark.parametrize("d", [1, 2, 3, 4, 5, 6])
def test_frobenius_resonance_positivity(d: int) -> None:
    alpha = [V.ONE]
    for r in range(1, d + 1):
        alpha.append(V.q_div(alpha[-1], Fraction(2 * r * (2 * d + 1 - 2 * r))))
    beta = [V.ZERO]
    for r in range(1, d):
        beta.append(V.q_div(beta[-1] + alpha[r - 1], Fraction((2 * r + 1) * (2 * d - 2 * r))))
    assert alpha[d - 1] > V.ZERO
    assert beta[d - 1] >= V.ZERO
    assert alpha[d - 1] + beta[d - 1] > V.ZERO


@pytest.mark.parametrize(
    "mu",
    [
        (1, 1, 1, 1),
        (1, 1, 1, 1, 1, 1),
        (2, 1, 1, 1),
        (2, 1, 1, 1, 1, 1),
        (3, 2, 1, 1, 1),
        (4, 3, 2, 1, 1, 1),
        (2, 2, 1, 1),
        (3, 3, 1, 1),
    ],
)
def test_calogero_moser_symbolic_equilibrium(mu: tuple[int, ...]) -> None:
    r, _, _ = V.two_core_and_quotient(mu)
    c = r * (r + 1) // 2
    p = V.mu_Kw_fast(mu)
    Q = p[c:]
    q1 = V.qpoly_deriv(Q)
    q2 = V.qpoly_deriv(q1)
    q3 = V.qpoly_deriv(q2)
    q4 = V.qpoly_deriv(q3)
    q1_sq = V.qpoly_mul(q1, q1)
    q1_cu = V.qpoly_mul(q1_sq, q1)
    q2_cu = V.qpoly_mul(V.qpoly_mul(q2, q2), q2)
    eight_q1cu_s2 = V.qpoly_add(
        V.qpoly_sub(V.qpoly_mul(q4, q1_sq), V.qpoly_scale(V.qpoly_mul(V.qpoly_mul(q1, q2), q3), Fraction(2))),
        q2_cu,
    )
    u3 = [V.ZERO, V.ZERO, V.ZERO, V.ONE]
    u4 = [V.ZERO, V.ZERO, V.ZERO, V.ZERO, V.ONE]
    E_poly = V.qpoly_sub(
        V.qpoly_sub(V.qpoly_mul(u4, q1_cu), V.qpoly_scale(q1_cu, Fraction(8 * c))),
        V.qpoly_mul(u3, eight_q1cu_s2),
    )
    _, rem = V.qpoly_divmod(E_poly, Q)
    assert rem == [V.ZERO]


@pytest.mark.parametrize("w", [2, 4, 6, 8, 10, 12])
def test_krein_adler_r0_characterization(w: int) -> None:
    for mu in V.partitions(w):
        r, _, _ = V.two_core_and_quotient(mu)
        if r != 0:
            continue
        H_mu = V.mu_Kw_fast(V.conjugate(mu))
        z_real = V.count_real_roots_with_mult(H_mu)
        assert (z_real == 0) == V.is_double_partition(mu)


@pytest.mark.parametrize("a,b", [(1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (4, 2)])
def test_two_column_unconditional_classification(a: int, b: int) -> None:
    mu = (2,) * a + (1,) * b
    w = 2 * a + b
    r, _, _ = V.two_core_and_quotient(mu)
    c_r = r * (r + 1) // 2
    v = (w - c_r) // 2
    p = V.mu_Kw_fast(mu)
    R = [p[c_r + 2 * j] for j in range(v + 1)]
    assert len(V.qpoly_gcd(R, V.qpoly_deriv(R))) == 1
    descartes_ok = all((((V.NEG_ONE if ((v - j) % 2 == 1) else V.ONE) * R[j]) > V.ZERO) for j in range(v + 1))
    is_rr = (V.count_real_roots_with_mult(R) == v) if descartes_ok else False
    assert is_rr == (a == 1 and b % 2 == 1)


@pytest.mark.parametrize("k1,k2", [(0, 1), (1, 2), (2, 3), (2, 5), (3, 7), (4, 9), (6, 11), (8, 15), (10, 19)])
def test_schur_hermite_coprimality(k1: int, k2: int) -> None:
    p1 = V.He(k1)[1:] if (k1 % 2 == 1) else V.He(k1)
    p2 = V.He(k2)[1:] if (k2 % 2 == 1) else V.He(k2)
    assert len(V.qpoly_gcd(p1, p2)) == 1


@pytest.mark.parametrize("mu", [(2, 2), (4, 4), (4, 4, 2, 2), (6, 6), (2, 2, 2, 2), (6, 6, 2, 2)])
def test_even_double_partition_e_vm1_zero(mu: tuple[int, ...]) -> None:
    p = V.mu_Kw_fast(mu)
    assert p[2] == V.ZERO


def test_strict_content_minimum_uniqueness_up_to_12() -> None:
    for w in range(1, 13):
        for mu in V.partitions(w):
            r, alpha, beta = V.two_core_and_quotient(mu)
            v = sum(alpha) + sum(beta)
            c1, _ = V.content_moments(mu)
            c1_min = -(v * (2 * r + 2 * v - 1))
            if V.is_staircase_tail(mu):
                assert c1 == c1_min
            else:
                assert c1 > c1_min


def test_manifest_and_all_16_certificates_present() -> None:
    manifest_path = ROOT.joinpath("certificates", "MANIFEST.json")
    assert manifest_path.exists()
    m = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert m["total_certificates"] == 16
    assert m["all_verified"] is True
    for entry in m["entries"]:
        assert entry["verified"] is True
        assert ROOT.joinpath("certificates", entry["file"]).exists()
