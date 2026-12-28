"""Generate closed arithmetic equalities for Rocq and the recursive kernel check."""


def examples(label, cases, expected):
    count = 0
    for count, (lhs, rhs) in enumerate(cases, 1):
        print(f"Example {label}_{count} : ({lhs}) = ({rhs}) := refl _.")
    if count != expected:
        raise ValueError(f"Generated {count} {label} examples, expected {expected}")


def signed():
    for a in range(-4, 5):
        for b in range(-4, 5):
            yield f"({a}) + ({b})", a + b
            yield f"({a}) - ({b})", a - b
            yield f"({a}) * ({b})", a * b
        for n in range(4):
            yield f"({a}) ^ {n}", a**n
    yield from [("-0x0", 0), ("-0x0F", -15), ("0xF", 15), ("-000", 0)]


def polynomials():
    for a, b in [(-2, -2), (-1, 1), (0, 0), (0, 1), (1, -2), (2, -3), (1, 2), (3, 0), (-3, 2)]:
        p = f"((X + ({a})) * (X + ({b})))"
        yield p, f"⟦{a*b}; {a+b}; 1; 0; 0⟧"
        for n, c in enumerate([a*b, a+b, 1, 0, 0]):
            yield f"coeff {p} {n}", f"({c})%Z"
        for x in [-2, 0, 1, 4]:
            yield f"eval {p} ({x})%Z", f"({(x+a)*(x+b)})%Z"
        yield f"{p} - X^2 - ({a+b}) * X", a*b
        yield f"{p} - {p}", 0
    yield from [("0^0", 1), ("X^0", 1), ("⟦0;0;0⟧", 0), ("⟦0;0;-1;0⟧", "-(X^2)"),
                ("X-X", 0), ("X^3-X*X*X", 0), ("(-0xA) + 10", 0), ("(-2)^3", -8),
                ("(X - 1)^3", "⟦-1; 3; -3; 1⟧")]


def divisions():
    for a in range(-20, 21):
        for b in range(-6, 7):
            if b:
                # Euclidean remainders are nonnegative even for a negative divisor.
                q, r = divmod(a, abs(b))
                yield a, b, q if b > 0 else -q, r


def main():
    print("""From HoTTM.Mathematics.Arithmetic Require Import Integers.
Local Open Scope nat_scope.
Local Open Scope integer_scope.""")
    examples("signed", signed(), 283)
    print("""Example natural : (2 + 3)%nat = 5%nat := refl _.
From HoTTM.Mathematics.Arithmetic Require Import Division.
Fail Check HoTTM.Mathematics.Arithmetic.FormalDifferences.integer_domain.
Fail Check (Division.divmod 7 0 (Division.signed_nonzero _)).
Fail Check (Division.divmod 7 (-0) (Division.signed_nonzero _)).""")
    examples("division", ((f"Division.divmod ({a}) ({b}) (Division.signed_nonzero _)",
                           f"(({q})%Z, {r}%nat)") for a, b, q, r in divisions()), 492)
    print("""From HoTTM.Mathematics.Arithmetic Require Import Polynomials.
Fail Check HoTTM.Mathematics.Arithmetic.FormalDifferences.integer_domain.
Local Open Scope polynomial_scope.""")
    examples("polynomial", polynomials(), 117)
    print("""Require HoTTM.Mathematics.Arithmetic.NaturalArithmetic.
Local Open Scope nat_scope.
Definition earlier (a d : ℕ) : ℤ × ℕ :=
  let v := NaturalArithmetic.natural_division a d in (Integer.of_nat v.1, v.2.1).""")
    examples("natural_division", ((f"Division.natural {a} {b-1}", f"earlier {a} {b-1}")
                                  for a, b, _, _ in divisions() if a >= 0 and b > 0), 126)


if __name__ == "__main__":
    main()
