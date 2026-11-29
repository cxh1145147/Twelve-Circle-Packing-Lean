"""Replay the paper arithmetic, bottom-row certificate and Lean acceptance suite."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
for entry in ("verify/verify_n12_seven.py", "verify/verify_n12_bottom.py", "evidence/n12_strip_final/accept.py"):
    print(f"Checking {entry}", flush=True)
    subprocess.run([sys.executable, "-B", entry], cwd=root, check=True)
