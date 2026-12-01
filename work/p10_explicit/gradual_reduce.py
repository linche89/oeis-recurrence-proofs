"""Precondition large integral row bases using exact changes of basis on truncated copies."""

from flint import fmpz_mat


def rounded_copy(basis, shift):
    """Round coordinates to multiples of 2**shift, and append an identity block."""
    n = basis.nrows()
    entries = []
    half = 1 << (shift - 1)
    for i in range(n):
        entries.extend((int(basis[i,j]) + half) >> shift for j in range(basis.ncols()))
        entries.extend(int(i == j) for j in range(n))
    return fmpz_mat(n, basis.ncols() + n, entries)


def gradual_reduce(basis, delta=0.75, step=24, log=None, transform=False):
    """Reduce a row basis. With transform=True return (R, U) satisfying R = U*B.

    The identity columns prevent nearly dependent rows in a truncated copy
    from producing unbounded row operations. Its image is the unimodular row
    transformation. Only these operations are applied to the exact basis.
    """
    if step < 1:
        raise ValueError("the number of precision bits per stage must be positive")
    n = basis.nrows()
    reduced = basis
    total = None
    shift = max(abs(int(a)).bit_length() for a in reduced.entries()) - step
    while shift > 0:
        truncated = rounded_copy(reduced, shift)
        # Read the unimodular transformation from the image of the identity block.
        small = truncated.lll(delta=delta)
        u = fmpz_mat(n, n, [small[i,basis.ncols()+j] for i in range(n) for j in range(n)])
        reduced = u * reduced
        if transform:
            total = u if total is None else u * total
        size = max(abs(int(a)).bit_length() for a in reduced.entries())
        if log:
            log(shift, size)
        if size - shift > 2 * step:
            break
        shift = min(shift-step, size-step)
    if not transform:
        return reduced.lll(delta=delta)
    final, last = reduced.lll(delta=delta, transform=True)
    return final, last if total is None else last * total
