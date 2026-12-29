"""Finite-mass dynamical check for the cosine ring, independent of F.

The basic data are independent replicated batches of forward trajectories.
The path reversal statistic includes both half drifts of each splitting step.
No simulated velocities enter either of the camera statistics.
"""
import csv
import hashlib
from pathlib import Path
from functools import lru_cache
import numpy as np
from blocks import projection, read_movie, sinusoid, brackets
from ring import prediction

SEED = 20261229
L = 32
H = .125
BATCH_SIZE = 512
BATCHES = 16
CASES = [(64, 8), (128, 4), (128, 8), (128, 16), (256, 8)]


def bath(q):
    return 1+.6*np.cos(2*np.pi*q)


@lru_cache(maxsize=2)
def predictor(a):
    _, w, f, mat = projection(a, 0., L//a, order=10)
    var = np.einsum("ij,ij->i", f @ mat, f)
    return w, f, f.T @ (3*w*var)


def camera(q, delta, a):
    """Batch version of blocks.read_block for exact ring images."""
    frames = q[a:-1:a]
    diff = np.diff(frames, axis=0)/delta
    w, f, lin = predictor(a)
    mu = f @ diff
    cube = w @ (mu*mu*mu)
    first = lin @ diff
    score = 0.
    for p in (frames[0], frames[-1]):
        grad = -1.2*np.pi*np.sin(2*np.pi*p)
        T = bath(p)
        score -= (.25*delta)*grad*(cube/T-first)/T
    return score


def one(inv, sub, index, size=BATCH_SIZE, compare=False):
    """r start, not a claim of exact finite-mass stationarity."""
    rng = np.random.Generator(np.random.PCG64DXSM([SEED, inv, sub, index]))
    delta = 1/inv
    step = 1/sub
    decay, amplitude = np.exp(-step), np.sqrt(-np.expm1(-2*step))
    q = np.arctan(2*np.tan(np.pi*(rng.random(size)-.5)))/np.pi
    T = bath(q)
    v = rng.normal(size=size)*np.sqrt(T)
    log_start = -1.5*np.log(T)-.5*v*v/T
    action = log_start.copy()
    images = np.empty((L+1, size))
    g, h = np.zeros(size), np.zeros(size)
    exact = H*inv*inv/L
    assert int(exact) == exact
    for _ in range(int(exact)):
        images[0] = q
        for j in range(1, L+1):
            for _ in range(sub):
                q += (.5*delta*step)*v
                middle = bath(q)
                next_v = decay*v+amplitude*np.sqrt(middle)*rng.normal(size=size)
                action += .5*(v*v-next_v*next_v)/middle
                v = next_v
                q += (.5*delta*step)*v
            images[j] = q
        for a, arr in ((1, g), (4, h)):
            values = camera(images, delta, a)
            if compare:
                other = read_movie(images[::a, 0], delta, 0, a, sinusoid, L//a, order=10)
                assert abs(values[0]-other) < 2.e-12
            arr += values
    T = bath(q)
    action += 1.5*np.log(T)+.5*v*v/T
    return np.column_stack((action, g, h))


def save(name, rows):
    with Path(name).open("w", newline="", encoding="utf8") as f:
        table = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        table.writeheader()
        table.writerows(rows)


def run():
    one(64, 4, 499, size=3, compare=True)
    rows, summary = [], []
    # A positive rescaling sets the limiting variance rate equal to twice the drift.
    factors, refs = [1.], [1.]
    for a in (1, 4):
        K, _, V, alpha = brackets(a, 0., L//a, 10)
        refs.append(K)
        factors.append(K/(V+alpha/L))
    rates = []
    for ref in refs:
        _, error, _ = prediction([H], size=96, quad=80, method="cos", multiplier=ref)
        rates.append((2*np.pi**2*.2*H*ref, error[0]))
    for inv, sub in CASES:
        rep = []
        for i in range(BATCHES):
            data = one(inv, sub, i)*np.asarray(factors)[None, :]
            digest = hashlib.sha256(data.astype("<f8").tobytes()).hexdigest()
            assert np.all(np.isfinite(data))
            rep.append(data)
            for j, instrument in enumerate(["full", "a1", "a4"]):
                col = data[:, j]
                rows.append(dict(inv_delta=inv, steps_per_unit=sub, batch=i, sensor=instrument,
                                 size=BATCH_SIZE, sum_score=float(col.sum()),
                                 sum_score2=float(col @ col), errors=int((col <= 0).sum()),
                                 batch_scores_sha256=digest))
        scores = np.vstack(rep)
        for j, instrument in enumerate(["full", "a1", "a4"]):
            col = scores[:, j]
            n = len(col)
            risk = np.mean(col <= 0)
            summary.append(dict(inv_delta=inv, steps_per_unit=sub, sensor=instrument,
                                paths=n, scale=factors[j], mean=np.mean(col),
                                mean_se=np.std(col, ddof=1)/np.sqrt(n), limiting_mean=rates[j][0],
                                error=risk, error_se=np.sqrt(risk*(1-risk)/n),
                                limiting_error=rates[j][1]))
        print(inv, sub, "paths", len(scores), "mean", scores.mean(axis=0),
              "error", (scores <= 0).mean(axis=0), flush=True)
    save("batches.csv", rows)
    save("simulation.csv", summary)
    return summary


if __name__ == "__main__":
    run()
