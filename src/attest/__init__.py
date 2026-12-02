"""Attest: a Lean verification companion for AI-assisted Python coding."""
import sys as _sys

# Python ints are unbounded, and so are Lean's; never truncate them in JSON.
if hasattr(_sys, "set_int_max_str_digits"):
    _sys.set_int_max_str_digits(0)

__version__ = "0.1.0"
