"""Numerical checks of the finite comparison and product formula; not a proof."""

import mpmath as mp


def coefficients(radius, count):
    for index in range(count):
        base = mp.sqrt(radius) * radius**index
        yield 2 * base / (1 + base**2)


def score(params, nodes):
    def pair(node):
        return (mp.fprod(1 + coeff * node for coeff in params),
                mp.fprod(1 - coeff * node for coeff in params))

    def determinant(low, high):
        return high[0] * low[1] - low[0] * high[1]

    low, middle, high = map(pair, nodes)
    bottom = determinant(low, high)
    assert bottom > 0
    return (determinant(middle, high) + determinant(low, middle)) / bottom


def response(radius, contacts, count):
    first, second, third = contacts

    def product(point):
        cosine = mp.cospi(2 * point)
        powers = (radius ** (2 * index) for index in range(1, count + 1))
        return mp.sinpi(point) * mp.fprod(
            1 - 2 * power * cosine / (1 + power**2) for power in powers)

    return ((product(third) * product(second - first)
             + product(first) * product(third - second))
            / (product(second) * product(third - first)))


def check(radius, contacts):
    with mp.workdps(115):
        radius = mp.mpf(radius)
        first, second, third = points = tuple(map(mp.mpf, contacts))
        nodes = [mp.cospi(angle) for angle in
                 (third + second - first, third - second + first, first + second - third)]
        assert nodes[0] < nodes[1] < nodes[2]
        params = list(coefficients(radius / 2, 16))
        previous = score(params, nodes)
        for index, coeff in enumerate(coefficients(radius, len(params))):
            assert coeff > params[index]
            params[index] = coeff
            current = score(params, nodes)
            assert current <= previous + mp.mpf('1e-95')
            previous = current
        count = int(mp.ceil(-100 * mp.log(10) / mp.log(radius))) + 2
        direct = response(radius, points, count)
        interpolated = score(list(coefficients(radius, count)), nodes)
        error = abs(interpolated / direct - 1)
        assert error < mp.mpf('1e-65')
        assert direct < response(radius / 2, points, count)
        print(radius, contacts, 'relative error', mp.nstr(error, 5))


if __name__ == '__main__':
    for test in [('0.001', ('0.001', '0.002', '0.003')),
                 ('0.24', ('0.25', '0.5', '0.75')),
                 ('0.51', ('0.000001', '0.000002', '0.999999')),
                 ('0.7', ('0.15', '0.55', '0.91')),
                 ('0.92', ('0.01', '0.45', '0.7'))]:
        check(*test)
