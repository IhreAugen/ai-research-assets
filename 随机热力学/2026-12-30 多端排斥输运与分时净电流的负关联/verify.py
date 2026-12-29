"""Audit the saved rounded tables by independent single-site enumeration.

No functions from the construction scripts are imported. A transition
probability follows from the two endpoint means and the chance to retain
a memory of the initial bit. Enumerate every endpoint sequence. For driven
arms independently integrate the one-site forward equation, traffic and
medium entropy in exposure time and add the endpoint entropy change.
"""
from pathlib import Path
from itertools import product
from math import log, log1p
import csv
from decimal import Decimal as D, getcontext
import numpy as np
from scipy.integrate import solve_ivp

getcontext().prec = 55
HERE = Path(__file__).resolve().parent


def rows(name):
    with (HERE/(name+".csv")).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def enumerate_one(p, moves):
    # Each move is (label, final mean, probability of no refresh).
    m1, m2, total = [D(0)]*3, [[D(0)]*3 for _ in range(3)], D(0)
    for b in product((0, 1), repeat=1+len(moves)):
        prob, current = p if b[0] else (1-p), p
        mark = [0]*3
        for k, (i, r, hold) in enumerate(moves):
            y = r+(b[k]-current)*hold
            assert 0 <= y <= 1
            prob *= y if b[k+1] else 1-y
            current = r
            if i != -1:
                mark[i] += b[k]-b[k+1]
        total += prob
        for i in range(3):
            m1[i] += mark[i]*prob
            for j in range(3):
                m2[i][j] += mark[i]*mark[j]*prob
    assert abs(total-1) < D("1e-48")
    return np.array([[m2[i][j]-m1[i]*m1[j] for j in range(3)] for i in range(3)])


def report(kind, idx, actual, target):
    errors = [abs(float(x)-float(y)) for x, y in zip(actual, target, strict=True)]
    assert max(errors) < 2.e-8, (kind, idx, errors)
    result.append((kind, idx, format(max(errors), ".10g")))


def read(C):
    return C[1, 1]/2, -C[0, 1], -C[1, 2], -C[0, 2]


def eq_case(p, n, events):
    seq = [(lab, p, (-t).exp()) for lab, t in events]
    cov = n*enumerate_one(p, seq)
    R = 2*p*(1-p)*n*sum(t for lab, t in events if lab == 1)
    return cov, R


def check_equilibrium():
    groups = rows("sites")
    for k, line in enumerate(rows("equilibrium")):
        C, R = np.full((3, 3), D(0)), D(0)
        for group in groups:
            if int(group["case"]) == k:
                events = list(enumerate(D(group[z]) for z in ("early", "middle", "late")))
                m, r = eq_case(D(group["density"]), int(group["sites"]), events)
                C += m
                R += r
        report("equilibrium", k, (*read(C), R), [line[z] for z in "h B F W R".split()])
    for k, line in enumerate(rows("capacity")):
        p = D(line["density"])
        C, R = np.full((3, 3), D(0)), D(0)
        for name, middle in [("shared", [(1, "middle_shared")]),
                             ("reused", [(1, "middle_first"), (-1, "hidden"),
                                         (1, "middle_second")])]:
            events = [(j, D(line[z])) for j, z in [(0, "outer"), *middle, (2, "outer")]]
            m, r = eq_case(p, int(line[name]), events)
            C += m
            R += r
        report("capacity", k, (*read(C), R), (.45, .35, .38, line["W"], 2.))


def H(y):
    return -y*log(y)-(1-y)*log1p(-y)


def check_driven(kind, idx, line):
    n = int(line["sites"])
    if kind == "arms":
        # Use vacancy as ODE coordinate to avoid subtraction at high density.
        y0, t, z = float(line["q"])/n, float(line["duration"]), float(line["z"])
        def reservoir(y):
            return y*(1+z)/(1-z+2*z*y)
    else:
        y0, t = 1-float(line["p"]), 1/n
        def reservoir(y):
            return 1-float(line["r"])
    def rhs(time, vec):
        y = vec[0]
        r = reservoir(y)
        return (r-y, n*((1-r)*y+r*(1-y)), n*(r-y)*(log(r)-log1p(-r)))
    meta = solve_ivp(rhs, (0., t), (y0, 0., 0.), method="DOP853",
                     rtol=5.e-13, atol=2.e-16)
    assert meta.success
    y, R, medium = meta.y[:, -1]
    cost = medium+n*(H(y)-H(y0))
    p0, p = 1-D(str(y0)), 1-D(str(y))
    moves = [(0, p0, 1-D(line["pre"])), (1, p, (-D(str(t))).exp()),
             (2, p, 1-D(line["post"]))]
    C = enumerate_one(p0, moves)*n
    h, B, F, W = read(C)
    if kind == "arms":
        report(kind, idx, (h, B, F, W, R, cost),
               [line[z] for z in "h B F W R Sigma".split()])
    else:
        report(kind, idx, (h, B-h, F-h, R, cost),
               [line[z] for z in "h X Y a Sigma".split()])


if __name__ == "__main__":
    result = []
    check_equilibrium()
    for kind in ("arms", "joint"):
        for idx, line in enumerate(rows(kind)):
            check_driven(kind, idx, line)
    with (HERE/"enumeration.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("file", "row_zero_based", "largest_discrepancy"))
        writer.writerows(result)
    print(len(result), "witnesses, worst", max(result, key=lambda row: float(row[-1])))
