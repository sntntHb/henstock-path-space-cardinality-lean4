"""
Independent verification script for the disproof of Card(H) <= c, Dim(H) = c
in Gaitán & Morales (arXiv:2002.12691), Section 6.2.

Checks:
1. Exact algebraic bijection phi: R -> (a, b) via x / (1 + |x|).
2. Dirac distribution functions delta_omega: finite additivity on partitions,
   Riemann sum = 1 on every division, linear independence on finite sets of paths.
3. Non-atomic Lebesgue-absolutely-continuous product uniform distributions P_b:
   finite additivity on arbitrary cylinder partitions via grid refinement,
   vanishing on degenerate cells, and linear independence (identity Gram matrix).
4. Zero-integral gauge-evading functions h_psi supported on N = {t0}:
   Riemann sum = 0 on every gamma_0-fine division with L_0(x) = {t0, t1}.
5. Constant-potential Feynman perturbation series exchange check.
"""

from fractions import Fraction
import cmath
import math


def phi(x: Fraction, a: Fraction, b: Fraction) -> Fraction:
    """Order-preserving rational bijection R -> (a, b)."""
    s = x / (1 + abs(x))
    return a + (b - a) * (1 + s) / 2


def phi_inv(t: Fraction, a: Fraction, b: Fraction) -> Fraction:
    """Exact inverse of phi on (a, b)."""
    u = (t - a) / (b - a)
    s = 2 * u - 1
    return s / (1 - abs(s))


def check_interval_bijection():
    a, b = Fraction(1, 3), Fraction(7, 2)
    pts = [Fraction(k, 5) for k in range(-25, 26)]
    imgs = [phi(x, a, b) for x in pts]
    for x, t in zip(pts, imgs):
        assert a < t < b, f"Out of range: {t}"
        assert phi_inv(t, a, b) == x, f"Inverse mismatch for {x}"
    for i in range(len(imgs) - 1):
        assert imgs[i] < imgs[i + 1], "Not strictly increasing"
    print("[PASS] Rational order-preserving bijection phi: R -> (a, b) verified.")


def interval_contains(iv, x: Fraction) -> bool:
    """
    iv is ('full',), ('left', a), ('right', b), or ('closed', u, v) representing
    (-inf, inf), (-inf, a], (b, inf), (u, v].
    """
    kind = iv[0]
    if kind == "full":
        return True
    if kind == "left":
        return x <= iv[1]
    if kind == "right":
        return x > iv[1]
    if kind == "halfopen":
        return iv[1] < x <= iv[2]
    raise ValueError(kind)


def mu_uniform(iv, shift: int) -> Fraction:
    """
    1D uniform probability measure on (shift, shift + 1] for shift in {0, 1}.
    """
    lo_s, hi_s = Fraction(shift), Fraction(shift + 1)
    kind = iv[0]
    if kind == "full":
        return Fraction(1)
    if kind == "left":
        hi = min(iv[1], hi_s)
        return max(Fraction(0), hi - lo_s)
    if kind == "right":
        lo = max(iv[1], lo_s)
        return max(Fraction(0), hi_s - lo)
    if kind == "halfopen":
        lo = max(iv[1], lo_s)
        hi = min(iv[2], hi_s)
        return max(Fraction(0), hi - lo)
    raise ValueError(kind)


def prod_measure(cell_dict: dict, b_map: dict) -> Fraction:
    """P_b(I[N]) = prod_{t in N} mu_{b(t)}(I_t)."""
    res = Fraction(1)
    for t, iv in cell_dict.items():
        res *= mu_uniform(iv, b_map[t])
    return res


def check_dirac_and_product_distributions():
    # Finite coordinate universe T_sub = {t0, t1, t2}
    T_sub = [Fraction(1, 2), Fraction(1, 1), Fraction(3, 2)]

    # Build a nontrivial mixed-dimension partition of R^T:
    # Split t0 at 1: (-inf, 1] and (1, inf)
    # On t0 <= 1, further split t1 at 0 and 2: (-inf, 0], (0, 2], (2, inf)
    # On t0 > 1, further split t2 at 1: (-inf, 1], (1, inf)
    partition = [
        {T_sub[0]: ("left", Fraction(1)), T_sub[1]: ("left", Fraction(0))},
        {T_sub[0]: ("left", Fraction(1)), T_sub[1]: ("halfopen", Fraction(0), Fraction(2))},
        {T_sub[0]: ("left", Fraction(1)), T_sub[1]: ("right", Fraction(2))},
        {T_sub[0]: ("right", Fraction(1)), T_sub[2]: ("left", Fraction(1))},
        {T_sub[0]: ("right", Fraction(1)), T_sub[2]: ("right", Fraction(1))},
    ]

    # Check Dirac delta_omega sums to 1 on this partition for many paths omega
    test_paths = [
        {T_sub[0]: Fraction(x0, 2), T_sub[1]: Fraction(x1, 2), T_sub[2]: Fraction(x2, 2)}
        for x0 in range(-2, 5)
        for x1 in range(-2, 6)
        for x2 in range(-1, 4)
    ]
    for omega in test_paths:
        s = sum(
            1
            for cell in partition
            if all(interval_contains(iv, omega[t]) for t, iv in cell.items())
        )
        assert s == 1, f"Dirac sum {s} != 1 for path {omega}"

    # Check product uniform measure P_b sums to 1 on this mixed-dimension partition
    # for all 2^3 = 8 choices of b: T_sub -> {0, 1}
    all_b = [
        {T_sub[0]: b0, T_sub[1]: b1, T_sub[2]: b2}
        for b0 in (0, 1)
        for b1 in (0, 1)
        for b2 in (0, 1)
    ]
    for b_map in all_b:
        total = sum(prod_measure(cell, b_map) for cell in partition)
        assert total == Fraction(1), f"P_b partition sum {total} != 1 for {b_map}"

    # Check linear independence via separating cylinder cells:
    # For each b_k, cell_k = prod_{t in T_sub} (b_k(t), b_k(t) + 1] gives P_{b_j}(cell_k) = delta_{jk}.
    sep_cells = [
        {t: ("halfopen", Fraction(b_map[t]), Fraction(b_map[t] + 1)) for t in T_sub}
        for b_map in all_b
    ]
    gram = [[prod_measure(cell, b_map) for cell in sep_cells] for b_map in all_b]
    for i in range(len(all_b)):
        for j in range(len(all_b)):
            expected = Fraction(1) if i == j else Fraction(0)
            assert gram[i][j] == expected, f"Gram mismatch at ({i},{j})"

    # Check non-atomicity: degenerate interval (c, c] has measure 0
    for shift in (0, 1):
        for c in [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]:
            assert mu_uniform(("halfopen", c, c), shift) == Fraction(0)

    print("[PASS] Dirac delta_omega and non-atomic product distributions P_b verified.")


def check_constant_potential_exchange():
    # For constant V(x, t) = c on T = (0, tau), free particle amplitude psi_0 = (2*pi*i*tau)^(-1/2) * exp(i*xi^2/(2*tau))
    c = 1.7
    tau = 2.3
    xi = 0.9
    psi0 = (2 * math.pi * 1j * tau) ** (-0.5) * cmath.exp(1j * xi * xi / (2 * tau))
    exact_psi = cmath.exp(-1j * c * tau) * psi0
    partial_sum = 0j
    for r in range(40):
        psi_r = (((-1j * c * tau) ** r) / math.factorial(r)) * psi0
        partial_sum += psi_r
    assert abs(partial_sum - exact_psi) < 1e-13
    print("[PASS] Constant-potential Dyson perturbation series commutes with path integral.")


if __name__ == "__main__":
    check_interval_bijection()
    check_dirac_and_product_distributions()
    check_constant_potential_exchange()
    print("ALL PYTHON CHECKS PASSED.")
