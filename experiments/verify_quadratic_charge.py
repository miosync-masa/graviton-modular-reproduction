"""Check the signed full-space PP improvement and the separated curvature commutator."""

import argparse
import math

import numpy as np
from numpy.polynomial.legendre import leggauss


def tt_packet(grid_size):
    # Unit Fourier normalization is used throughout. Multiplying by |k|^4
    # makes the packet smooth at the origin despite the projector denominator.
    half_width = 9.0
    step = 2 * half_width / grid_size
    points = -half_width + step * np.arange(grid_size)
    k = np.stack(np.meshgrid(points, points, points, indexing="ij"), axis=-1)
    k_squared = np.sum(k * k, axis=-1)
    outer = k[..., :, None] * k[..., None, :]
    plane = k_squared[..., None, None] * np.eye(3) - outer
    source = np.array([[2, 1, 0], [1, -1, -1], [0, -1, 0]], dtype=float)
    trace = np.einsum("...ij,ij->...", plane, source)
    packet = plane @ source @ plane - trace[..., None, None] * plane / 2
    weight = np.exp(-np.sum(k * k * np.array([0.5, 0.65, 0.9]), axis=-1))
    z = packet * weight[..., None, None]
    p = 1j * np.cross(k[..., :, None], z, axisa=-2, axisb=-2, axisc=-2)
    return k, k_squared, z, p, step


def derivative_norm_squared(values, step):
    """Sum the L2 norms of all first derivatives on the Fourier grid."""
    result = 0.0
    for axis in range(3):
        symbol_shape = [1] * values.ndim
        symbol_shape[axis] = values.shape[axis]
        symbol = 2j * math.pi * np.fft.fftfreq(values.shape[axis], d=step)
        spectrum = np.fft.fft(values, axis=axis, norm="ortho")
        result += np.sum(np.abs(spectrum * symbol.reshape(symbol_shape)) ** 2)
    return float(result) * step**3


def quadratic_check(grid_size):
    k, k_squared, z, p, step = tt_packet(grid_size)
    np.testing.assert_allclose(np.einsum("...i,...ij->...j", k, z), 0, atol=1e-12)
    np.testing.assert_allclose(np.trace(z, axis1=-2, axis2=-1), 0, atol=1e-12)
    z_norm = np.sum(z**2) * step**3
    p_norm = np.sum(np.abs(p)**2) * step**3
    np.testing.assert_allclose(p_norm, np.sum(k_squared[..., None, None] * z**2) * step**3)

    z_gradient = 1j * k[..., :, None, None] * z[..., None, :, :]
    grad_moment = derivative_norm_squared(z_gradient, step)
    curl_moment = derivative_norm_squared(p, step)
    for radius in (0.8, 1.7, 3.2):
        grad_charge = (radius * p_norm - grad_moment / radius) / 2
        curl_charge = (radius * p_norm - curl_moment / radius) / 2
        correction = -z_norm / radius
        np.testing.assert_allclose(grad_charge - curl_charge, correction, rtol=1e-8)
        print(f"R={radius:3.1f}, (grad-curl)/(-||Z||^2/R) = "
              f"{(grad_charge - curl_charge) / correction:.12f}")


def commutator_check():
    # Divide the separated commutator by i G hbar. Radial averaging amounts
    # to a mixture of these spherical averages, inside the harmonic domain.
    mu, weights = leggauss(48)
    for radius, distance, smear_radius in ((1.0, 1.7, 0.2), (1.9, 3.1, 0.45)):
        separation = np.sqrt(distance**2 + smear_radius**2 + 2 * distance * smear_radius * mu)
        cosine = (distance + smear_radius * mu) / separation
        legendre_4 = (35 * cosine**4 - 30 * cosine**2 + 3) / 8
        value = np.dot(weights / 2, -24 * legendre_4 / (radius * separation**5))
        expected = -24 / (radius * distance**5)
        np.testing.assert_allclose(value, expected, rtol=2e-13)
        print(f"R={radius:3.1f}, d={distance:3.1f}, commutator/(i G hbar) = {value:.10f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, default=40)
    args = parser.parse_args()
    if args.grid < 32 or args.grid % 2:
        parser.error("--grid must be even and at least 32")
    quadratic_check(args.grid)
    commutator_check()


if __name__ == "__main__":
    main()
