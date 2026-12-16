"""Run the paper checks from any working directory."""

import argparse
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CORE = (
    "experiments/verify_weyl_flow.py",
    "experiments/verify_quadratic_charge.py",
)
SUPPLEMENT = (
    "experiments/pp_maximal_diamond_check.py",
    "experiments/york_pp_lapse.py",
)
INDEPENDENT = (
    "independent/verify_radial_operator.py",
    "independent/verify_boundary_kernel.py",
    "independent/verify_fixed_volume.py",
    "independent/verify_fixed_volume_electric.py",
    "independent/verify_proof_steps.py",
)
ARCHIVE = (
    "archive/semicl.py",
    "archive/dress.py",
    "archive/a3.py",
    "archive/edge.py",
    "archive/edge2.py",
    "archive/audit19.py",
    "archive/a4grav.py",
    "archive/a4red.py",
    "archive/a4full.py",
    "archive/a3canon.py",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core-only", action="store_true")
    parser.add_argument("--archive", action="store_true")
    parser.add_argument("--independent", action="store_true",
                        help="also run the independent SymPy/SciPy checks")
    args = parser.parse_args()
    if args.core_only and args.archive:
        parser.error("--core-only and --archive cannot be combined")
    scripts = CORE if args.core_only else CORE + SUPPLEMENT
    if args.independent:
        scripts += INDEPENDENT
    if args.archive:
        scripts += ARCHIVE
    for relative_path in scripts:
        path = ROOT / relative_path
        print(f"\n{relative_path}", flush=True)
        subprocess.run([sys.executable, "-E", str(path)], cwd=path.parent, check=True)
    print(f"\n{len(scripts)} scripts completed", flush=True)


if __name__ == "__main__":
    main()
