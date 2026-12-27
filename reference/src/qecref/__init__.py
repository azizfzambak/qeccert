"""Compare any decoder with the most likely decision of the error model, shot by shot, with certified bounds."""
__version__ = "0.6.0"

from .compare import Comparison, compare, wrong_shots
from .model import ErrorModel
from .reference import Certificates, FastDecoder, Reference

__all__ = ["Certificates", "Comparison", "ErrorModel", "FastDecoder", "Reference", "compare", "wrong_shots"]
