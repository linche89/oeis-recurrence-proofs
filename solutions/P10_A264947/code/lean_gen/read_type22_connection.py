"""Read the six original type-22 elliptic connections, quartic and amplitude."""
import hashlib
import json
from pathlib import Path
from read_type4_connection import ONE, VARS, add, decode, emit, exact_quotient, mul, power, scale


def main():
    path = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
            "continuation_10_14" / "spectral22" / "connection22.json")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "c6252bae02d47be421fff9b51f73035521fe826e643db138d88ae067e5a40c51":
        raise ValueError("unexpected type-22 connection archive")
    data = json.loads(raw)
    delta, scale_d = decode(data["Delta"])
    n, scale_n = decode(data["N"])
    h, scale_h = decode(data["H"])
    if scale_d != scale(ONE, 16) or scale_n != scale(ONE, 4) or scale_h != ONE:
        raise ValueError("unexpected discriminant or amplitude normalization")
    # Coefficient rows of 16 Delta and 16 N^2, in increasing degree in X.
    for poly in (delta, power(n, 2)):
        for j in range(5):
            emit({(0, y, t): c for (x, y, t), c in poly.items() if x == j})
    y = VARS["y"]
    emit(scale(mul(power(add(y, scale(ONE, -4)), 2), h), 16))
    G = mul(h, decode("t*(t-1)*(9*t-1)*y*(y-4)*(y+12*t)*((9*t**2-10*t+1)*y**2+(-96*t**2+32*t)*y+256*t**2)")[0])
    emit(G)
    for axis, factor in (("y", 2), ("t", 4)):
        den = scale(G, factor)

        def cleared(text, multiple):
            a, b = decode(text)
            q = exact_quotient(multiple, b)
            if q is None:
                raise ValueError("an archived denominator does not divide its declared multiple")
            return mul(a, q)

        for i, row in enumerate(data["connections"][axis]):
            num = {}
            for j, entry in enumerate(row):
                num = add(num, mul(power(VARS["X"], j), cleared(entry, den)))
            emit(num)
            # One certified y primitive has an extra y pole. Keep this factor
            # separate from the connection matrix's common denominator.
            emit(cleared(data["certificates"][axis][i], mul(y, den)))


if __name__ == "__main__":
    main()
