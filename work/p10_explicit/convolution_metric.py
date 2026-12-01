"""Certify a height bound using the convolution of the full common top symbol.

The floating-point predictor only chooses integer linear functionals D.
The proof uses their exact coefficients and the exact residual
2^p W E_J - D A for the convolution matrix A. E_J selects edge coordinates
of the integral quotient Z, so A Z is the top coefficient row of Y.
"""

import argparse
import math
from time import perf_counter

from flint import arb, arb_poly, ctx, fmpz_mat, fmpz_poly

from certify_space_height import gram_lower, projected_spaces
from project_rref import archives
from symbol_coordinates import symbol_data


def ceil_sqrt(a):
    return 0 if not a else 1 + math.isqrt(int(a) - 1)


def round_shift(a, shift):
    return (int(a) + (1 << (shift-1))) >> shift


def dual_rows(f, t, indices, scale_bits, precision):
    """Choose integer dual vectors using prediction with a Toeplitz Gram matrix."""
    complement = sorted(set(range(t+1)) - set(indices))
    if complement and complement != list(range(complement[0], complement[-1]+1)):
        raise ValueError("projection should leave a contiguous interior")
    width = len(f) + t
    additions = list(reversed(sorted(indices, key=lambda j: (min(j, t-j), j))))
    left, right = ((complement[0], complement[-1]) if complement
                   else (additions[0]+1,additions[0]))
    corr_int = [sum(a*b for a,b in zip(f, f[j:])) for j in range(t+1)]
    with ctx.workprec(precision):
        corr = [(arb(a)/corr_int[0]).mid() for a in corr_int]
        one = arb(1)
        factor = arb_poly(f)
        polynomial, variance = [one], one
        rows = []
        for k in range(t+1):
            if not variance > 0:
                raise ValueError("predictor lost positivity; increase --precision")
            if k >= len(complement):
                j = additions[k-len(complement)]
                if j == left-1:
                    left = j
                    coefficients = polynomial[::-1]
                elif j == right+1:
                    right = j
                    coefficients = polynomial
                else:
                    raise ValueError("edge growth is noncontiguous")
                multiplier = ((1 << scale_bits)/(variance*corr_int[0]).sqrt()).mid()
                signal = factor * arb_poly([(x*multiplier).mid() for x in coefficients])
                data = [int((a.mid()+arb("0.5")).mid().floor().unique_fmpz())
                        for a in signal]
                rows.append([0]*left + data + [0]*(width-left-len(data)))
            if k < t:
                reflection = (sum((a*corr[j+1] for j,a in enumerate(polynomial)),
                                  arb(0))/variance).mid()
                polynomial = [(-reflection*polynomial[-1]).mid()] + [
                    (polynomial[j-1] - reflection*polynomial[-1-j]).mid()
                    for j in range(1,k+1)] + [polynomial[-1]]
                variance = (variance*(one-reflection*reflection)).mid()
    return additions, rows


def convolution_metric(f, t, indices, mahler_exp, precision=1024):
    """Return integer W and a certified upper factor ||W Z_J|| <= K H_Y."""
    scale_bits = 460
    shift = scale_bits + mahler_exp - max(math.comb(t,j).bit_length() for j in indices) - 30
    additions, rows = dual_rows(f, t, indices, scale_bits, precision)
    reverse_factor = fmpz_poly(f[::-1])
    binoms = [math.comb(t,j) for j in range(t+1)]
    lookup = {j:i for i,j in enumerate(indices)}
    wrows, residual_square = [], 0
    for row in rows:
        convolution = fmpz_poly(row) * reverse_factor
        ds = [int(convolution[j+len(f)-1]) for j in range(t+1)]
        w = [round_shift(ds[j], shift) for j in indices]
        weighted = sum(abs((w[lookup[j]] << shift if j in lookup else 0) - v)*binoms[j]
                       for j,v in enumerate(ds))
        residual_square += weighted**2
        wrows.append(w)
    w = fmpz_mat(wrows)
    if any(w[i,lookup[j]] for i in range(len(indices)) for j in additions[:i]):
        raise ArithmeticError("rounding failed to preserve triangularity; increase precision")
    diagonal = [abs(int(w[i,lookup[j]])) for i,j in enumerate(additions)]
    if not all(diagonal):
        raise ArithmeticError("singular surrogate metric")
    # ||D||_2^2 <= max row sum of |DD^T| by symmetry. Each Z_j is bounded
    # by binom(t,j)*sqrt(width)*H_Y/2^mahler_exp from the exact symbol.
    dual = fmpz_mat(rows)
    gram = dual*dual.transpose()
    dual_bound = ceil_sqrt(max(sum(abs(gram[i,j]) for j in range(gram.ncols()))
                               for i in range(gram.nrows())))
    upper_num = (dual_bound << mahler_exp) + ceil_sqrt(residual_square)
    upper_den = 1 << (shift+mahler_exp)
    return w, upper_num, upper_den, sum(math.log2(v) for v in diagonal)


def transformed_graph(graph_block, modulus, metric):
    rank, k = graph_block.shape
    dimension = rank + k
    basis = fmpz_mat(dimension,dimension)
    for i in range(rank):
        basis[i,i] = 1
        for j in range(k):
            basis[i,rank+j] = int(graph_block[i,j])
    for j in range(rank,dimension):
        basis[j,j] = modulus
    return basis*metric.transpose()


def density_transition(d, k, modulus, logdet, numerator, denominator, output_width):
    log_volume = (d*math.log(math.pi)/2-math.lgamma(d/2+1))/math.log(2)
    log_radius = math.log2(numerator)-math.log2(denominator)+math.log2(output_width)/2
    return (logdet+k*math.log2(modulus)-log_volume)/d-log_radius


def full_metric_pivots(graph_block, modulus, x_limit, f, mahler_exp, coordinate_order,
                       quotient_degree, output_width, delta=.70):
    """Return Q' information coordinates of reduced rows within the certified X radius.

    The modular graph is [I | graph_block] on coordinate_order; f convolves
    the integral Q' to the highest-degree polynomial of the quotient X.
    """
    from gradual_reduce import gradual_reduce
    rank, k = graph_block.shape
    dimension = rank+k
    if (len(coordinate_order) != dimension or len(set(coordinate_order)) != dimension or
            output_width != len(f)+quotient_degree):
        raise ValueError("inconsistent metric projection dimensions")
    w, num, den, logdet = convolution_metric(list(map(int,f)), quotient_degree,
                                              list(map(int,coordinate_order)), mahler_exp)
    threshold = density_transition(dimension,k,modulus,logdet,num,den,output_width)
    print(f"full convolution metric: X density transition={threshold:.2f} bits",flush=True)
    basis = transformed_graph(graph_block,modulus,w)
    reduced, transform = gradual_reduce(basis,delta=delta,transform=True)
    if transform*basis != reduced:
        raise ArithmeticError("inconsistent change of basis")
    squared_bound = (int(x_limit)*num)**2 * output_width // den**2
    hits = []
    for i in range(dimension):
        # Pivot columns of the graph basis are [I | 0]^T.
        pivot_values = [int(transform[i,j]) for j in range(rank)]
        norm = sum(reduced[i,j]**2 for j in range(dimension))
        if any(pivot_values) and norm <= squared_bound:
            hits.append((norm,pivot_values))
    if abs(transform.det()) != 1:
        raise ArithmeticError("non-unimodular change of basis")
    lower = gram_lower(reduced*reduced.transpose(),1024)
    minimum = 1+math.isqrt((lower*den**2-1)//(output_width*num**2))
    print(f"required_X_bits={minimum.bit_length()} on all fitting primes; "
          f"requested X budget {'excluded' if minimum > x_limit else 'not excluded by this bound'}",
          flush=True)
    return [values for _,values in sorted(hits)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pattern", default="V_p*.npz")
    parser.add_argument("--min-prime", type=int, default=2)
    parser.add_argument("--max-prime", type=int)
    parser.add_argument("--target", choices=["Y","X","X211"], default="Y",
                        help="height of Y, its quotient by L31 (X), or its quotient by L211 (X211)")
    parser.add_argument("--dimension", type=int, required=True)
    parser.add_argument("--precision", type=int, default=1024)
    parser.add_argument("--delta", type=float, default=.70)
    parser.add_argument("--progress", action="store_true", help="show the stages of lattice reduction")
    parser.add_argument("--metric-only", action="store_true")
    args = parser.parse_args()
    st = perf_counter()
    files = [x for x in archives(args.pattern) if x[0] >= args.min_prime
             and (args.max_prime is None or x[0] <= args.max_prime)]
    if not files:
        parser.error("no input archives")
    print("primes:", ",".join(str(p) for p,_ in files),flush=True)
    f, b = symbol_data()
    # The fixed L31 top symbol has content 2. Verify it is a unit modulo
    # every input prime; verify the characteristic-zero divisibility used here.
    from height_symbol import COMPS, primitive_symbol, mahler_witness
    terms = dict(COMPS)["31"]
    top_degree = max(map(len, terms))-1
    c = math.gcd(*(row[top_degree] for row in terms if len(row)>top_degree))
    g, rem = divmod(fmpz_poly(f),primitive_symbol(terms))
    if c != 2 or rem or g.content() != 1 or any(p==2 for p,_ in files):
        raise ArithmeticError("unexpected top symbol structure")
    piv, graph, modulus, profile = projected_spaces(files, 662, f)
    if profile[1] != 62:
        raise ValueError("expected V62")
    r, width = graph.shape
    d = args.dimension
    if not r < d < width:
        parser.error("expected rank < dimension < quotient width")
    live = [j for j in range(width) if j not in piv and graph[:,j].any()]
    live.sort(key=lambda j: (min(j,width-1-j),j))
    indices = piv + live[:d-r]
    if args.target == "Y":
        factor, exponent = [2*x for x in f], b+1
    elif args.target == "X211":
        # top(Y) = 2 F Z. The primitive type-211 top symbol has unit content;
        # hence top(Y/L211) = +/- 2 (F / prim(top(L211))) Z.
        from verify661_local import X, endpoint_factor, integer_content, load_components
        other = load_components()["211"]
        if integer_content(other) != 1 or endpoint_factor(other, 663-len(other), X, None).degree() != 0:
            raise ArithmeticError("the integer right quotient by L211 requires additional denominators")
        other_terms = dict(COMPS)["211"]
        other_degree = max(map(len,other_terms))-1
        other_content = math.gcd(*(row[other_degree] for row in other_terms if len(row)>other_degree))
        h, rem = divmod(fmpz_poly(f),primitive_symbol(other_terms))
        if other_content != 1 or rem or h.content() != 1:
            raise ArithmeticError("unexpected type-211 top symbol structure")
        factor, exponent = [2*int(x) for x in h], mahler_witness(h,7)[1]+1
    else:
        g = g if g.leading_coefficient()>0 else -g
        factor, exponent = list(map(int,g)), mahler_witness(g,7)[1]
    output_width = len(factor) + width-1
    w, num, den, logdet = convolution_metric(factor, width-1, indices, exponent,args.precision)
    transition = density_transition(d,d-r,modulus,logdet,num,den,output_width)
    print(f"rank={r} dimension={d} M_bits={modulus.bit_length()} "
          f"density_transition={transition:.2f} "
          f"metric_s={perf_counter()-st:.2f}",flush=True)
    if args.metric_only:
        return
    basis = transformed_graph(graph[:,indices[r:]],modulus,w)
    from gradual_reduce import gradual_reduce
    report = None
    if args.progress:
        def report(shift, size):
            print(f"truncation={shift} reduced_entry_bits={size} elapsed_s={perf_counter()-st:.1f}",
                  flush=True)
    reduced, transform = gradual_reduce(basis, transform=True,delta=args.delta,log=report)
    if transform*basis != reduced or abs(transform.det()) != 1:
        raise ArithmeticError("unverified change of basis")
    lower = gram_lower(reduced*reduced.transpose(),args.precision)
    # W can preserve a non-strict bound here, so round up a rational square
    # root exactly; the squared height times output_width*num^2 is >= lower*den^2.
    bound = 1+math.isqrt((lower*den**2-1)//(output_width*num**2))
    print(f"required_{args.target}_bits={bound.bit_length()} elapsed_s={perf_counter()-st:.2f}",flush=True)


if __name__ == "__main__":
    main()
