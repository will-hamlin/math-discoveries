"""Check both reply tables, the opening map and the small-board tests."""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

for command in (["openings.py"], ["check.py"], ["-m", "unittest", "-q", "test_check"]):
    subprocess.run([sys.executable, "-B", *command], cwd=HERE, check=True)
