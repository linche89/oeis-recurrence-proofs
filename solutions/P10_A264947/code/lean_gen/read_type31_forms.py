"""Type-31 integer Hermite rows in (r,t), with uniform 4tG connection denominator."""
import sys
from read_type31_chart import ROOT
from read_type211_forms import emit_forms


if __name__ == "__main__":
    emit_forms(ROOT / "orbit31_certificate.json",
               "baf82cdf8c3abcaf616999197c72e8bf5f413760d3c01278cbb7645450ed82ad",
               "a37fae06da73fdf784eafe5e202aadb44174b2bcfb1845fe094bd1b0ace173c8",
               16, 9, [0, 4], [0, 4], sys.argv[1:])
