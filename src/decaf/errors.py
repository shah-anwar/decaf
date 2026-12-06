"""Errors raised by the DeCAF reference engine."""

__all__ = ["DecafError", "MoveError", "WellFormednessError"]


class DecafError(ValueError):
    """An invalid framework or evaluation request."""


class WellFormednessError(DecafError):
    """A violation of Definition 3 or 4."""


class MoveError(DecafError):
    """An append-only move could not be admitted."""
