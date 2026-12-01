"""Emit the two small factors and the primitive theta rows used by Lean."""
import argparse
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "independent"))
from compact_euler_remainders import load

def write(label):
    base,_,G,S=load(label)
    target=Path(__file__).resolve().parents[2]/"certificates"/f"compact_euler_{label}.csv"
    rows=[G,S,*base]
    with target.open("w",encoding="ascii",newline="\n") as f:
        for row in rows:
            f.write(",".join(map(str,row)) if row else "0")
            f.write("\n")
    print(f"{target.name}: {target.stat().st_size} bytes")
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("labels",nargs="+",choices=["211","31"])
    for label in parser.parse_args().labels:write(label)
