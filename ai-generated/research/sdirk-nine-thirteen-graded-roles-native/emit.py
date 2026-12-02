"""Shared output convention for the typed-role emitters; no arithmetic input."""
from hashlib import sha256
from pathlib import Path
import sys

pre = 'SDIRK9Graded'
src = Path(__file__).resolve().parents[2] / 'lean/RKCert/ReviewedNative'
