"""Compare the TT Hamilton equations with the four-dimensional Weyl Lie derivative."""

import argparse
from itertools import permutations

import numpy as np


EPSILON = np.zeros((3, 3, 3))
for axes in permutations(range(3)):
    inversions = sum(axes[i] > axes[j] for i in range(3) for j in range(i + 1, 3))
    EPSILON[axes] = (-1) ** inversions


def transverse_traceless(tensor, wave_vector):
    direction = wave_vector / np.linalg.norm(wave_vector)
    plane = np.eye(3) - np.outer(direction, direction)
    return plane @ tensor @ plane - np.sum(plane * tensor) * plane / 2


def spatial_curl(gradient):
    return np.einsum("iab,abj->ij", EPSILON, gradient)


def symmetrize(tensor):
    return (tensor + tensor.T) / 2


def geometric_flow(wave_vector, frequency, amplitude, lapse, lapse_gradient):
    """Return electric and magnetic changes from the all-down Weyl tensor."""
    covector = np.r_[-frequency, wave_vector]
    metric = np.zeros((4, 4), dtype=complex)
    metric[1:, 1:] = amplitude
    derivative = -np.einsum("ij,k,l->ijkl", metric, covector, covector)
    curvature = (derivative.transpose(0, 2, 3, 1) + derivative.transpose(2, 0, 1, 3)
                 - derivative.transpose(0, 2, 1, 3) - derivative.transpose(2, 0, 3, 1)) / 2
    jacobian = np.zeros((4, 4))
    jacobian[0, 1:] = lapse_gradient
    jacobian[1:, 0] = lapse_gradient
    variation = -1j * frequency * lapse * curvature
    variation += np.einsum("am,anrs->mnrs", jacobian, curvature)
    variation += np.einsum("an,mars->mnrs", jacobian, curvature)
    variation += np.einsum("ar,mnas->mnrs", jacobian, curvature)
    variation += np.einsum("as,mnra->mnrs", jacobian, curvature)
    electric = variation[0, 1:, 0, 1:]
    magnetic = -np.einsum("iab,jab->ij", EPSILON, variation[0, 1:, 1:, 1:]) / 2
    return np.stack((electric, magnetic))


def hamiltonian_flow(wave_vector, frequency, amplitude, x, radius, lapse, a):
    """Use the TT-projected Hamilton equations and differentiate on the slice."""
    p = -0.5j * frequency * amplitude
    wave_squared = wave_vector @ wave_vector
    hessian = -1 / radius

    # E-dot = -Delta Pi(NP - (-Delta)^(-1) P/R). The projected gradient
    # term cancels the scalar Hessian contribution on the round background.
    electric = (lapse * wave_squared - 2j * (a @ wave_vector)) * p
    electric += 2j * symmetrize(np.outer(wave_vector, p @ a))

    # P-dot = -Pi[-div(N grad h)]/2. B-dot is its spatial curl.
    projected = (lapse * wave_squared - 1j * (a @ wave_vector) + 2 * hessian) * amplitude
    projected += 2j * symmetrize(np.outer(wave_vector, amplitude @ a))
    gradient = np.empty((len(x), 3, 3), dtype=complex)
    for axis in range(3):
        gradient[axis] = 1j * wave_vector[axis] * projected
        gradient[axis] += (a[axis] * wave_squared - 1j * hessian * wave_vector[axis]) * amplitude
        gradient[axis] += 2j * hessian * symmetrize(np.outer(wave_vector, amplitude[:, axis]))
    magnetic = -spatial_curl(gradient) / 2
    return np.stack((electric, magnetic)), p


def verify(trials, seed):
    rng = np.random.default_rng(seed)
    dual_errors = []
    einstein_errors = []
    for _ in range(trials):
        radius = rng.uniform(0.8, 3.2)
        direction = rng.normal(size=3)
        x = radius * rng.uniform(0.2, 1.7) * direction / np.linalg.norm(direction)
        lapse = (radius**2 - x @ x) / (2 * radius)
        a = -x / radius
        lie = np.zeros((2, 3, 3))
        tt = np.zeros_like(lie)
        p_sum = np.zeros((3, 3))
        for _ in range(4):
            k = rng.normal(size=3)
            freq = rng.choice((-1, 1)) * np.linalg.norm(k)
            raw = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            h = transverse_traceless(symmetrize(raw), k) * np.exp(1j * (k @ x))
            lie += geometric_flow(k, freq, h, lapse, a).real
            flow, p = hamiltonian_flow(k, freq, h, x, radius, lapse, a)
            tt += flow.real
            p_sum += p.real
        np.testing.assert_allclose(tt, lie, atol=2e-11, rtol=2e-11)
        # Use one common denominator for all electric and magnetic components.
        scale = np.abs(lie).max()
        if scale == 0:
            raise ValueError("relative error is undefined on a vanishing Lie derivative")
        dual_errors.append(np.abs(tt - lie).max() / scale)
        einstein = tt.copy()
        einstein[0] += p_sum / radius
        einstein_errors.append(np.abs(einstein - lie).max() / scale)

    print(f"{trials} four-wave samples, seed {seed}, NumPy {np.__version__}")
    print(f"max dual relative error = {max(dual_errors):.5e}")
    print(f"min Einstein relative error = {min(einstein_errors):.5f}")
    print(f"median Einstein relative error = {np.median(einstein_errors):.5f}")
    if max(dual_errors) > 1e-11:
        raise AssertionError("dual flow does not reproduce the Weyl Lie derivative")
    if max(einstein_errors) < 1e-3:
        raise AssertionError("test data did not expose the Einstein electric mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=64)
    parser.add_argument("--seed", type=int, default=19)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("--trials must be positive")
    verify(args.trials, args.seed)


if __name__ == "__main__":
    main()
