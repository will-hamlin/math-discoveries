"""Check the two-shape conjecture and its extension on finite cases."""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

for command in (["check.py"], ["check_many.py", "--sides", "6", "--through", "28"]):
    subprocess.run([sys.executable, "-B", *command], cwd=HERE, check=True)
