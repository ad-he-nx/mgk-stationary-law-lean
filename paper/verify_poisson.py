"""Reproduce the two-server Poisson calculation with exact fractions.

This checks the numerical inequalities independently of Lean's scalar method.
Run with Python 3. No third-party packages are needed.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

SERVICE = Q(1, 2)
HORIZON = 24


def taylor(degree):
    return sum((-SERVICE) ** i / factorial(i) for i in range(degree + 1))


def finite_complement(exp_probability, exp_subtracted):
    """Bound the complementary probability and its integral.

    Both quantities increase with exp_probability and decrease with
    exp_subtracted. Clipping the integrals of the Poisson weights at
    zero keeps every product monotone, even for very small probabilities.
    """
    s, n = SERVICE, HORIZON
    weights = [s ** i / factorial(i) for i in range(2 * n)]
    mass = [exp_probability * a for a in weights]
    area = [max(Q(0), 1 - exp_subtracted * sum(weights[:i + 1]))
            for i in range(2 * n)]

    @lru_cache(None)
    def no_crossing(j, i):
        if j == n:
            return Q(1)
        return sum(mass[d] * no_crossing(j + 1, i + d)
                   for d in range(2 * j + 2 - i))

    probability = sum(mass[i] * no_crossing(1, i) for i in range(2))
    integral = sum(area[i] * no_crossing(j, i)
                   for j in range(1, n + 1) for i in range(2 * j))
    return probability, integral


def require(condition):
    if not condition:
        raise ArithmeticError("An exact rational inequality failed.")


def report(title, lower, upper, places=18):
    """Round endpoints outwards only for printing."""
    scale = 10 ** places

    def show(k):
        return f"{k // scale}.{k % scale:0{places}d}"

    print(f"{title} in [{show(int(lower * scale // 1))}, "
          f"{show(int(-((-upper * scale) // 1)))}]")


def main():
    s, n = SERVICE, HORIZON
    lo, hi = taylor(31), taylor(32)
    q = Q(9, 32)
    require(0 < lo < hi < 1 and 1 / (16 * lo ** 3) < q < 1)
    p_error = q ** (n+1) / (1 - q)
    m_error = s * q ** (n+1) * (n+1 - n*q) / (1 - q) ** 2
    require(p_error < Q("2.35e-14") and m_error < Q("2.99e-13"))
    p_lo, m_lo = finite_complement(lo, hi)
    p_hi, m_hi = finite_complement(hi, lo)
    probability = 1 - p_hi, 1 - p_lo + p_error
    mean = n * s - m_hi, n * s - m_lo + m_error
    require(Q("0.0965444995178") < probability[0] <= probability[1]
            < Q("0.0965444995179"))
    require(Q("0.0189703336547") < mean[0] <= mean[1] < Q("0.0189703336551"))
    # The unrounded intervals and the scalar-root intervals bound the
    # same numbers independently. Their intersection must be nonempty.
    require(max(probability[0], Q("0.096544499517824"))
            < min(probability[1], Q("0.096544499517825")))
    require(max(mean[0], Q("0.018970333654783"))
            < min(mean[1], Q("0.018970333654784")))
    print("M/D/2 with rate 1, deterministic service 1/2 and 24 checks")
    report("Probability remainder bound", p_error, p_error, 21)
    report("Mean remainder bound", m_error, m_error, 21)
    report("P(W > 0)", *probability)
    report("E[W]", *mean)
    print("All rational inequalities passed.")


if __name__ == "__main__":
    main()
