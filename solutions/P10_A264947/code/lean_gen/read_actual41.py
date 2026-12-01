"""Emit signed decimal rows from the published A264947 coefficient archive."""

import gzip
import hashlib
import json
import sys
from pathlib import Path


archives = {
    "actual41": ("actual41_primitive.json.gz", "bc62af807ddb6b09e9b67d8d04f99116054e8730afbde09c01cde7a5fc5a7cd4"),
    "pair28": ("actual41_short/compact_pair28_primitive.json.gz", "cf6e36934d22558fb295ac6155cfcd01fe8b080dc4823a43bfe50605886852e3"),
    "kernel20": ("actual41_short/residual_pair_K20.json.gz", "c8a35918d80641c6c9e16afa0680dab85c4616c95e88cc40daf414373ba8e59d"),
    "compact31": ("actual41_short/compact31_primitive.json.gz", "2e8c966e7d43817e32f8bce4b00f5e7ce7e244af1bd46fd13cca96010ae3717f"),
    "compact211": ("actual41_short/compact211_primitive.json.gz", "ec4aa8a98c4b384b01434292fb811c71c31df0f452c5414e2cd3fbef93365745"),
}
name = sys.argv[1] if len(sys.argv) > 1 else "actual41"
relative_path, expected_hash = archives[name]
archive = Path(__file__).resolve().parents[2] / "certificates" / relative_path
data = archive.read_bytes()
if hashlib.sha256(data).hexdigest() != expected_hash:
    raise ValueError(f"unexpected A264947 {name} archive")

rows = json.loads(gzip.decompress(data))["coefficients"]
for row in rows:
    sys.stdout.write(",".join(str(int(value, 16)) for value in row) + "\n")
